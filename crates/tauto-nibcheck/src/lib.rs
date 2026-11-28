pub use tauto_surface::{direct, nibstd, surface};

pub mod cycle;
pub mod host;
pub mod lin;
pub mod lower;
pub mod rows;
pub mod types;

/// Makes what the checks of a program read with the library's references
/// keep of the prelude for the life of the process: the prelude, its types
/// and its rows. Each is made once, by the first thread that asks, and a
/// thread that asks meanwhile waits for it; calling this on a thread of its
/// own makes them while the program is still being read.
pub fn prepare_prelude() {
    let prelude = types::resolved_prelude();
    types::prelude_report_of(prelude);
    lower::prelude_rows(prelude);
}
