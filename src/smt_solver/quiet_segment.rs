/// Temporarily suppresses `log` info/debug/trace output and Z3 verbose logging.
///
/// Intended for auxiliary solver runs (e.g., during CEGAR refinement), where the
/// nested encode-and-check passes should stay quiet to avoid cluttering the main output.
///
/// TODO: This should use thread-local settings when multi-threaded execution is introduced.
pub struct QuietSegment {
    /// The original log level.
    log_level: log::LevelFilter,
    /// Whether Z3 verbose logging was originally enabled.
    z3_verbose: bool,
}

impl QuietSegment {
    pub fn begin() -> Self {
        let z3_verbose = z3::get_global_param("verbose").as_deref() == Some("1");
        if z3_verbose {
            z3::set_global_param("verbose", "0");
        }
        let log_level = log::max_level();
        log::set_max_level(log::LevelFilter::Warn);
        Self {
            log_level,
            z3_verbose,
        }
    }

    pub fn end(self) {
        log::set_max_level(self.log_level);
        if self.z3_verbose {
            z3::set_global_param("verbose", "1");
        }
    }
}
