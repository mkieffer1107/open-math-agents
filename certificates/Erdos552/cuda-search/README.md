# Rust bindings for the Ramsey graph searches

`ramsey_cuda` runs three CUDA searches for a four-cycle-free graph on 134 vertices with minimum degree eleven. The puncture search enumerates twelve marks on a 135-element circle with one or two repeated distances. The layer search uses two groups of 67 vertices with separate edge labels. The ruler search starts with eleven marks whose pairwise distances are distinct, then tests each possible twelfth mark. Each search writes candidate descriptions. A candidate still needs a graph reconstruction and a check of every vertex pair.

The safe Rust functions call the native CUDA code in the same process. A completed call returns the number of prefix ranks visited, counts at each filter, and elapsed seconds. It atomically replaces the requested candidate file on success. An error leaves an existing result intact. Use a separate output filename for each concurrent shard.

Build on Linux with Cargo, an NVIDIA CUDA toolkit with `nvcc`, and a compatible C++ compiler. The crate has no external Rust dependencies. `RAMSEY_CUDA_ARCH` selects the GPU's numeric compute capability and defaults to `89`. The build embeds native machine code and PTX for the selected architecture.

```sh
cargo build --release --offline
target/release/ramsey-cuda puncture 1 642 0 256 0 10000 puncture-marks.txt
target/release/ramsey-cuda layers 7 0 64 200000 layer-marks.txt
target/release/ramsey-cuda rulers 443 0 1 9244 1 ruler-extensions.txt
```

In a Rust caller, choose the shard and pass the destination for the candidate rows.

```rust
use ramsey_cuda::{layers, SearchError, Shard};

fn main() -> Result<(), SearchError> {
    let report = layers(7, Shard::new(0, 64)?, 200_000, "layer-marks.txt")?;
    println!("{} prefix ranks", report.ranks);
    Ok(())
}
```

## Hardware replay

An NVIDIA L4 ran the Rust entry points over 9,017 puncture prefixes, 129,061 two-layer prefixes and one positive-control ruler prefix. The last case recovered an eleven-mark modular ruler after 15,375 shift tests and checked all 124 possible twelfth marks. None passed the final filter. The original C++ launchers agreed on the reported stages, and independent scalar implementations agreed on the candidate files and the filter counts they compute. A rejected call also preserved the contents of an existing output file. [Per-search verification counts](checks/verified.json)

To replay the positive control, build the Rust executable, then run the following commands from the crate directory. The two candidate files are empty for this example. Both programs report one ruler and 124 tested extensions. The Python script checks the published marks and the independent derivation of prefix 9,244. [Buratti and Stinson, Table 1](https://doi.org/10.26493/1855-3974.2374.9ff)

```sh
c++ -std=c++17 -O3 checks/ruler135_replay.cpp -o ruler-replay
target/release/ramsey-cuda rulers 443 0 1 9244 1 ruler-gpu.txt
./ruler-replay 443 0 1 9244 1 ruler-cpu.txt
cmp ruler-gpu.txt ruler-cpu.txt
python3 checks/ruler135_positive.py
```

The exact 123-leaf Ramsey coloring comes from a symmetric incidence design. [Construction, graph, and independent checkers](../Star123.md)
