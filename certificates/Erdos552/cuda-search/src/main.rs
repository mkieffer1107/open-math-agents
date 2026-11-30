use ramsey_cuda::{layers, puncture, rulers, PunctureShape, RulerShape, Shard};
use std::env;
use std::ffi::OsString;
use std::process::ExitCode;
use std::str::FromStr;

const USAGE: &str = "ramsey-cuda puncture DEFECT SHAPE SHARD SHARDS FIRST TASKS OUTPUT\nramsey-cuda layers CROSS_LABELS SHARD SHARDS TASKS OUTPUT\nramsey-cuda rulers SHAPE SHARD SHARDS FIRST TASKS OUTPUT";

fn number<T: FromStr>(arg: &OsString, name: &str) -> Result<T, String> {
    arg.to_str()
        .and_then(|text| text.parse().ok())
        .ok_or_else(|| format!("invalid {name}"))
}

fn run() -> Result<(), String> {
    let argv: Vec<_> = env::args_os().skip(1).collect();
    let report = match argv.as_slice() {
        [mode] if mode == "--help" || mode == "-h" => {
            println!("{USAGE}");
            return Ok(());
        }
        [mode, defect, shape, index, total, first, tasks, output] if mode == "puncture" => {
            let shape = match number::<u16>(shape, "shape")? {
                642 => PunctureShape::SixFourTwo,
                633 => PunctureShape::SixThreeThree,
                552 => PunctureShape::FiveFiveTwo,
                543 => PunctureShape::FiveFourThree,
                _ => return Err("shape must be 642, 633, 552 or 543".into()),
            };
            let shard = Shard::new(number(index, "shard index")?, number(total, "shard count")?)
                .map_err(|e| e.to_string())?;
            puncture(
                number(defect, "defect")?,
                shape,
                shard,
                number(first, "first task")?,
                number(tasks, "task count")?,
                output,
            )
        }
        [mode, b, index, total, tasks, output] if mode == "layers" => {
            let shard = Shard::new(number(index, "shard index")?, number(total, "shard count")?)
                .map_err(|e| e.to_string())?;
            layers(
                number(b, "cross-layer label count")?,
                shard,
                number(tasks, "task count")?,
                output,
            )
        }
        [mode, shape, index, total, first, tasks, output] if mode == "rulers" => {
            let shape = match number::<u16>(shape, "shape")? {
                443 => RulerShape::FourFourThree,
                533 => RulerShape::FiveThreeThree,
                542 => RulerShape::FiveFourTwo,
                551 => RulerShape::FiveFiveOne,
                632 => RulerShape::SixThreeTwo,
                641 => RulerShape::SixFourOne,
                _ => return Err("shape must be 443, 533, 542, 551, 632 or 641".into()),
            };
            let shard = Shard::new(number(index, "shard index")?, number(total, "shard count")?)
                .map_err(|e| e.to_string())?;
            rulers(
                shape,
                shard,
                number(first, "first task")?,
                number(tasks, "task count")?,
                output,
            )
        }
        _ => return Err(USAGE.into()),
    }
    .map_err(|e| e.to_string())?;
    print!("ranks={}", report.ranks);
    for (stage, count) in report.counters {
        print!(" {stage}={count}");
    }
    println!(" seconds={:.6}", report.seconds);
    Ok(())
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(message) => {
            eprintln!("{message}");
            ExitCode::from(2)
        }
    }
}
