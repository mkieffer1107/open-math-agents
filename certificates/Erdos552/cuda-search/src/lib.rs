//! Safe, in-process Rust entry points for the Erdős 552 CUDA searches.
use std::ffi::{CStr, CString};
use std::fmt;
use std::os::raw::{c_char, c_int};
use std::os::unix::ffi::OsStrExt;
use std::path::Path;

#[repr(C)]
#[derive(Default)]
struct NativeReport {
    ranks: u64,
    counters: [u64; 10],
    seconds: f64,
}

extern "C" {
    fn ramsey_puncture(
        defect: c_int,
        shape: c_int,
        shard: c_int,
        shards: c_int,
        first: c_int,
        tasks: c_int,
        path: *const c_char,
        result: *mut NativeReport,
        error: *mut c_char,
        error_size: usize,
    ) -> c_int;
    fn ramsey_layers(
        b: c_int,
        shard: c_int,
        shards: c_int,
        tasks: c_int,
        path: *const c_char,
        result: *mut NativeReport,
        error: *mut c_char,
        error_size: usize,
    ) -> c_int;
    fn ramsey_rulers(
        shape: c_int,
        shard: c_int,
        shards: c_int,
        first: c_int,
        tasks: c_int,
        path: *const c_char,
        result: *mut NativeReport,
        error: *mut c_char,
        error_size: usize,
    ) -> c_int;
}

#[derive(Debug)]
pub enum SearchError {
    Argument(&'static str),
    Kernel { code: i32, message: String },
}

impl fmt::Display for SearchError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Argument(msg) => f.write_str(msg),
            Self::Kernel { code, message } => write!(f, "CUDA search returned {code}: {message}"),
        }
    }
}
impl std::error::Error for SearchError {}

/// Selects ranks congruent to `index` modulo `total` in the kernel's enumeration.
#[derive(Clone, Copy, Debug)]
pub struct Shard {
    index: c_int,
    total: c_int,
}

impl Shard {
    pub fn new(index: u32, total: u32) -> Result<Self, SearchError> {
        if index >= total || total > c_int::MAX as u32 {
            return Err(SearchError::Argument(
                "the shard index must be below a positive signed 32-bit shard count",
            ));
        }
        Ok(Self {
            index: index as c_int,
            total: total as c_int,
        })
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PunctureShape {
    SixFourTwo,
    SixThreeThree,
    FiveFiveTwo,
    FiveFourThree,
}

impl PunctureShape {
    fn code(self) -> i32 {
        match self {
            Self::SixFourTwo => 642,
            Self::SixThreeThree => 633,
            Self::FiveFiveTwo => 552,
            Self::FiveFourThree => 543,
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub enum RulerShape {
    FourFourThree,
    FiveThreeThree,
    FiveFourTwo,
    FiveFiveOne,
    SixThreeTwo,
    SixFourOne,
}

impl RulerShape {
    fn code(self) -> i32 {
        match self {
            Self::FourFourThree => 443,
            Self::FiveThreeThree => 533,
            Self::FiveFourTwo => 542,
            Self::FiveFiveOne => 551,
            Self::SixThreeTwo => 632,
            Self::SixFourOne => 641,
        }
    }
}

#[derive(Debug)]
pub struct SearchReport {
    pub ranks: u64,
    pub seconds: f64,
    pub counters: Vec<(&'static str, u64)>,
}

const PUNCTURE_STAGES: &[&str] = &[
    "A",
    "canonA",
    "B",
    "canonB",
    "C",
    "canonC",
    "intrinsic",
    "shift_tests",
    "hosts",
];
const LAYER_STAGES: &[&str] = &[
    "sidonB", "canonB", "sidonC", "canonC", "sidonA", "canonA", "zero", "one", "two", "more",
];
const RULER_STAGES: &[&str] = &[
    "A",
    "canonA",
    "canonB",
    "canonC",
    "shift_tests",
    "rulers",
    "tested_extensions",
    "unique_pair_sums",
    "no_order3_coset",
    "hosts",
];

fn tasks_as_int(tasks: u32) -> Result<c_int, SearchError> {
    if tasks == 0 || tasks > c_int::MAX as u32 {
        return Err(SearchError::Argument(
            "the task count must be positive and fit in a signed 32-bit integer",
        ));
    }
    Ok(tasks as c_int)
}

fn launch(
    path: &Path,
    stages: &'static [&'static str],
    call: impl FnOnce(*const c_char, &mut NativeReport, *mut c_char, usize) -> c_int,
) -> Result<SearchReport, SearchError> {
    let name = CString::new(path.as_os_str().as_bytes())
        .map_err(|_| SearchError::Argument("the output path contains a NUL byte"))?;
    let mut native = NativeReport::default();
    let mut error = [0 as c_char; 1024];
    let status = call(name.as_ptr(), &mut native, error.as_mut_ptr(), error.len());
    if status != 0 {
        error[error.len() - 1] = 0;
        // The last byte is NUL and the buffer lives until conversion finishes.
        let message = unsafe { CStr::from_ptr(error.as_ptr()) }
            .to_string_lossy()
            .into_owned();
        return Err(SearchError::Kernel {
            code: status,
            message,
        });
    }
    Ok(SearchReport {
        ranks: native.ranks,
        seconds: native.seconds,
        counters: stages.iter().copied().zip(native.counters).collect(),
    })
}

/// Searches 12 marks modulo 135 with one or two repeated unsigned differences.
/// Each output row contains the twelve marks of a candidate host.
pub fn puncture(
    defect: u8,
    shape: PunctureShape,
    shard: Shard,
    first: u32,
    tasks: u32,
    output: impl AsRef<Path>,
) -> Result<SearchReport, SearchError> {
    if !(1..=2).contains(&defect) || (defect == 1 && shape == PunctureShape::FiveFourThree) {
        return Err(SearchError::Argument(
            "unsupported defect and residue-class shape",
        ));
    }
    let tasks = tasks_as_int(tasks)?;
    let first = c_int::try_from(first)
        .map_err(|_| SearchError::Argument("the initial task exceeds a signed 32-bit integer"))?;
    launch(
        output.as_ref(),
        PUNCTURE_STAGES,
        |file, result, err, size| {
            // The native call is synchronous. Its output pointers are live for the entire call.
            unsafe {
                ramsey_puncture(
                    defect.into(),
                    shape.code(),
                    shard.index,
                    shard.total,
                    first,
                    tasks,
                    file,
                    result,
                    err,
                    size,
                )
            }
        },
    )
}

/// Searches two 67-vertex layers with 5, 6, or 7 labels between layers.
/// Each output row records the cross-layer label count and the three label sets.
pub fn layers(
    b: u8,
    shard: Shard,
    tasks: u32,
    output: impl AsRef<Path>,
) -> Result<SearchReport, SearchError> {
    if !(5..=7).contains(&b) {
        return Err(SearchError::Argument(
            "the cross-layer label count must be 5, 6, or 7",
        ));
    }
    let tasks = tasks_as_int(tasks)?;
    launch(output.as_ref(), LAYER_STAGES, |file, result, err, size| {
        // The native call is synchronous. Its output pointers are live for the entire call.
        unsafe {
            ramsey_layers(
                b.into(),
                shard.index,
                shard.total,
                tasks,
                file,
                result,
                err,
                size,
            )
        }
    })
}

/// Extends eleven-mark modular Golomb rulers at order 135 by one mark and
/// reports every candidate surviving the cycle and progression filters.
pub fn rulers(
    shape: RulerShape,
    shard: Shard,
    first: u32,
    tasks: u32,
    output: impl AsRef<Path>,
) -> Result<SearchReport, SearchError> {
    let tasks = tasks_as_int(tasks)?;
    let first = c_int::try_from(first)
        .map_err(|_| SearchError::Argument("the initial task exceeds a signed 32-bit integer"))?;
    launch(output.as_ref(), RULER_STAGES, |file, result, err, size| {
        // The native call completes its work before the borrowed buffers expire.
        unsafe {
            ramsey_rulers(
                shape.code(),
                shard.index,
                shard.total,
                first,
                tasks,
                file,
                result,
                err,
                size,
            )
        }
    })
}
