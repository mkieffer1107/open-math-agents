use std::env;
use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::process::Command;

fn run(command: &mut Command) {
    let status = command
        .status()
        .unwrap_or_else(|e| panic!("{command:?}: {e}"));
    assert!(status.success(), "{command:?} returned {status}");
}

fn nvcc_path() -> PathBuf {
    let name = env::var_os("NVCC").unwrap_or_else(|| OsString::from("nvcc"));
    let path = Path::new(&name);
    if path.components().count() > 1 {
        return path.to_owned();
    }
    env::split_paths(&env::var_os("PATH").unwrap_or_default())
        .map(|dir| dir.join(&name))
        .find(|candidate| candidate.is_file())
        .expect("nvcc was not found. Load the CUDA toolkit or set NVCC.")
}

fn main() {
    for key in ["NVCC", "CUDA_HOME", "CUDA_PATH", "RAMSEY_CUDA_ARCH", "AR"] {
        println!("cargo:rerun-if-env-changed={key}");
    }
    println!("cargo:rerun-if-changed=native/ramsey_search.h");
    println!("cargo:rerun-if-changed=native/search_support.hpp");
    let nvcc = nvcc_path();
    let arch = env::var("RAMSEY_CUDA_ARCH").unwrap_or_else(|_| "89".to_owned());
    assert!(
        (2..=3).contains(&arch.len()) && arch.bytes().all(|b| b.is_ascii_digit()),
        "RAMSEY_CUDA_ARCH must be a numeric compute capability such as 89"
    );
    let gencode = format!("arch=compute_{arch},code=[sm_{arch},compute_{arch}]");
    let output = PathBuf::from(env::var_os("OUT_DIR").unwrap());
    let mut objects = Vec::new();
    for stem in ["puncture135", "two_layer", "ruler135"] {
        let source = format!("native/{stem}.cu");
        println!("cargo:rerun-if-changed={source}");
        let object = output.join(format!("{stem}.o"));
        run(Command::new(&nvcc)
            .args([
                "-std=c++17",
                "-O3",
                "-DRAMSEY_LIBRARY",
                "-Xcompiler=-fPIC",
                "-gencode",
                &gencode,
                "-c",
                &source,
                "-o",
            ])
            .arg(&object));
        objects.push(object);
    }
    let archive = output.join("libramsey_cuda_native.a");
    run(
        Command::new(env::var_os("AR").unwrap_or_else(|| "ar".into()))
            .arg("crs")
            .arg(&archive)
            .args(objects),
    );
    println!("cargo:rustc-link-search=native={}", output.display());
    let real_nvcc = nvcc
        .canonicalize()
        .expect("could not resolve the CUDA compiler path");
    let root = env::var_os("CUDA_HOME")
        .or_else(|| env::var_os("CUDA_PATH"))
        .map(PathBuf::from)
        .unwrap_or_else(|| real_nvcc.parent().unwrap().parent().unwrap().to_owned());
    let target_arch = env::var("CARGO_CFG_TARGET_ARCH").unwrap();
    for lib in [
        root.join("lib64"),
        root.join("lib"),
        root.join("targets")
            .join(format!("{target_arch}-linux"))
            .join("lib"),
    ] {
        if lib.is_dir() {
            println!("cargo:rustc-link-search=native={}", lib.display());
        }
    }
    println!("cargo:rustc-link-lib=static=ramsey_cuda_native");
    println!("cargo:rustc-link-lib=dylib=cudart");
    println!("cargo:rustc-link-lib=dylib=stdc++");
}
