//! Achates: reads C through clang into a typed intermediate representation.

mod check;
mod clang;
mod compdb;
mod convert;
mod dump;
mod emit;
mod equiv;
mod frontend;
mod fsx;
mod ir;
mod offsetof;
mod probe;
mod scan;
mod survey;
mod target;
mod tools;
mod types;

#[cfg(test)]
mod golden_tests;
#[cfg(test)]
mod tests;

use std::path::PathBuf;
use std::process::ExitCode;

use anyhow::{Context as _, Result, bail};
use clap::{Parser, Subcommand};

#[derive(Debug, Parser)]
#[command(version, about)]
struct Cli {
    #[command(subcommand)]
    command: Command,
}

#[derive(Debug, Subcommand)]
enum Command {
    /// One line per function defined in the selected files: fully
    /// represented, or which constructs are not.
    Survey {
        #[arg(long)]
        compile_commands: PathBuf,
        /// Path prefix such as `misc/`, or a glob such as `misc/b*.c`;
        /// `<files>:<f>,<g>` takes only the functions `f`, `g` of the
        /// files and what they call there. May be given several times.
        #[arg(long, required = true)]
        select: Vec<String>,
        #[command(flatten)]
        inlines: Inlines,
    },
    /// Write Lean definitions for the selected functions as a Lake project,
    /// and say for each function whether it was emitted and why not.
    Emit {
        #[arg(long)]
        compile_commands: PathBuf,
        /// Files as `survey` selects them; may be given several times.
        #[arg(long, required = true)]
        select: Vec<String>,
        /// More files to emit after the selected ones, selected like
        /// `--select`; may be given several times. Their static objects
        /// are numbered after the selection's, so the selection's own
        /// definitions do not change, and a function of theirs that the
        /// selection calls is its emitted definition over this
        /// selection's static objects.
        #[arg(long = "with")]
        with: Vec<String>,
        /// Directory of the Lake project to write.
        #[arg(long)]
        out: PathBuf,
        /// Root namespace of the emitted Lean.
        #[arg(long, default_value = "Emitted")]
        name: String,
        /// The Lean runtime the project depends on; defaults to the one in
        /// the Achates source tree this binary was built from.
        #[arg(long)]
        runtime: Option<PathBuf>,
    },
    /// Write, for each C function with a Rust counterpart in the Aeneas
    /// output, the Lean theorem that the two are equal, and try to prove
    /// each by fixed tactic tiers.
    Equiv(EquivArgs),
    /// Run emitted definitions against the compiled C they came from, on
    /// generated inputs, and say for each function whether they agree.
    Check {
        #[arg(long)]
        compile_commands: PathBuf,
        /// Files as `survey` selects them; may be given several times.
        #[arg(long, required = true)]
        select: Vec<String>,
        /// More files to emit and not check, selected like `--select`;
        /// may be given several times. A function of theirs that the
        /// checked ones call is then its emitted definition, where
        /// otherwise the check would need a model of it.
        #[arg(long = "with")]
        with: Vec<String>,
        /// Root namespace of the emitted Lean.
        #[arg(long, default_value = "Emitted")]
        name: String,
        #[arg(long)]
        runtime: Option<PathBuf>,
        /// Directory for the emitted project, the drivers and their builds.
        #[arg(long, default_value = "target/check")]
        work: PathBuf,
        /// Check only this function; may be given several times.
        #[arg(long = "function")]
        functions: Vec<String>,
        /// Inputs generated per function.
        #[arg(long, default_value_t = 10_000)]
        count: usize,
        #[arg(long, default_value_t = 1)]
        seed: u64,
        /// Most planted bugs tried per function; 0 skips them.
        #[arg(long, default_value_t = 24)]
        mutants: usize,
        /// Functions checked at the same time; defaults to the number of cores.
        #[arg(long)]
        jobs: Option<usize>,
        /// A file with the compiler arguments for the C harness, one per
        /// line, in place of each function's own compile command.
        #[arg(long)]
        cflags_file: Option<PathBuf>,
        /// A file with the linker arguments, one per line: the library
        /// that holds the rest of the program.
        #[arg(long)]
        link_file: Option<PathBuf>,
        /// Where to write the result as JSON.
        #[arg(long)]
        json: Option<PathBuf>,
    },
    /// Print one function's IR.
    Dump {
        #[arg(long)]
        compile_commands: PathBuf,
        /// Files as `survey` selects them; may be given several times.
        #[arg(long, required = true)]
        select: Vec<String>,
        #[arg(long)]
        function: String,
        #[command(flatten)]
        inlines: Inlines,
        /// Print JSON for programs instead of text for people.
        #[arg(long)]
        json: bool,
    },
}

#[derive(Debug, clap::Args)]
struct EquivArgs {
    #[arg(long)]
    compile_commands: PathBuf,
    /// Files as `survey` selects them; may be given several times.
    #[arg(long, required = true)]
    select: Vec<String>,
    /// The files `emit` was given beside the selection (its `--with`).
    #[arg(long = "with")]
    with: Vec<String>,
    /// The project `achates emit` wrote for the selection.
    #[arg(long)]
    c_project: PathBuf,
    /// The Lean file Aeneas wrote for the port.
    #[arg(long)]
    rust_lean: PathBuf,
    /// The bridge Lake project that builds both sides.
    #[arg(long)]
    lake_dir: PathBuf,
    /// Where the outputs go: the Lake project itself (the default) for the
    /// selection whose proofs are its library `Equiv`, or a directory of
    /// it that is the source directory of the library `<Root>Equiv`.
    #[arg(long)]
    out: Option<PathBuf>,
    /// Search for proofs; without it only the statements are written.
    #[arg(long)]
    prove: bool,
    /// Lean processes to run at once.
    #[arg(long, default_value_t = 4)]
    jobs: usize,
    /// Search every theorem as if `tiers.json` were empty (it is still
    /// written afterwards).
    #[arg(long)]
    no_cache: bool,
    /// Search only these theorems (names separated by commas), without
    /// the cache; prints their tries and writes no output file. Without
    /// `--prove`, prints the tier each would start at.
    #[arg(long, value_delimiter = ',')]
    only: Vec<String>,
    /// With `--only` and `--prove`, writes the module and the cache entry
    /// of each theorem proved, so that a later run's callers import it.
    #[arg(long, requires = "only")]
    keep: bool,
}

#[derive(Debug, clap::Args)]
struct Inlines {
    /// Leave out the header functions with a body that the selected
    /// functions reach through calls; by default they are added.
    #[arg(long)]
    no_reachable_inlines: bool,
}

fn run(cli: Cli) -> Result<String> {
    match cli.command {
        Command::Survey {
            compile_commands,
            select,
            inlines,
        } => {
            let entries = compdb::load(&compile_commands)?;
            let picked = compdb::select_all(&entries, &select)?;
            let with = !inlines.no_reachable_inlines;
            Ok(survey::render(&survey::run(&refs(&picked), with)?))
        }
        Command::Emit {
            compile_commands,
            select,
            with,
            out,
            name,
            runtime,
        } => {
            let entries = compdb::load(&compile_commands)?;
            let (picked, beside) = with_beside(&entries, &select, &with)?;
            let runtime = runtime
                .unwrap_or_else(|| PathBuf::from(concat!(env!("CARGO_MANIFEST_DIR"), "/lean")));
            emit::run(
                &refs(&picked),
                &beside,
                &emit::Options { out, name, runtime },
            )
        }
        Command::Equiv(args) => run_equiv(args),
        Command::Check {
            compile_commands,
            select,
            with,
            name,
            runtime,
            work,
            functions,
            count,
            seed,
            mutants,
            jobs,
            cflags_file,
            link_file,
            json,
        } => {
            let entries = compdb::load(&compile_commands)?;
            let (picked, given) = with_beside(&entries, &select, &with)?;
            let opts = check::Options {
                name,
                runtime: runtime
                    .unwrap_or_else(|| PathBuf::from(concat!(env!("CARGO_MANIFEST_DIR"), "/lean"))),
                work,
                functions,
                count,
                seed,
                mutants,
                jobs: jobs.unwrap_or_else(|| {
                    std::thread::available_parallelism().map_or(1, std::num::NonZero::get)
                }),
                cflags_file,
                link_file,
                given,
            };
            check_report(&check::run(&refs(&picked), &opts, None)?, json.as_deref())
        }
        Command::Dump {
            compile_commands,
            select,
            function,
            inlines,
            json,
        } => {
            let entries = compdb::load(&compile_commands)?;
            let picked = compdb::select_all(&entries, &select)?;
            run_dump(
                &refs(&picked),
                &function,
                !inlines.no_reachable_inlines,
                json,
            )
        }
    }
}

/// The entries `select` picks, then those `with` picks that it does not,
/// with the paths of the latter: the files given beside the selection.
fn with_beside(
    entries: &[compdb::Entry],
    select: &[String],
    with: &[String],
) -> Result<(Vec<compdb::Entry>, Vec<PathBuf>)> {
    let mut picked = compdb::select_all(entries, select)?;
    let mut beside = Vec::new();
    for e in compdb::select_all(entries, with)? {
        if !picked.iter().any(|p| p.path == e.path) {
            beside.push(e.path.clone());
            picked.push(e);
        }
    }
    Ok((picked, beside))
}

/// The entries `picked` as the commands take them.
fn refs(picked: &[compdb::Entry]) -> Vec<&compdb::Entry> {
    picked.iter().collect()
}

/// Writes the check's report as JSON to `json`, if given, and returns its
/// summary; an error, after printing the summary, when any function
/// disagrees.
fn check_report(report: &check::Report, json: Option<&std::path::Path>) -> Result<String> {
    if let Some(path) = json {
        fsx::write(path, report.json()?.as_bytes())?;
    }
    let summary = report.summary();
    if report.any_disagreement() {
        write_stdout(&summary)?;
        bail!("the emitted Lean and the compiled C disagree; see above");
    }
    Ok(summary)
}

/// Each definition of `function` in `picked`, as text or JSON.
fn run_dump(
    picked: &[&compdb::Entry],
    function: &str,
    with_inlines: bool,
    json: bool,
) -> Result<String> {
    let mut out = String::new();
    // A header function reached from several files is printed once.
    let mut printed = std::collections::BTreeSet::new();
    for e in picked {
        let loaded = frontend::load(e, with_inlines)?;
        for f in loaded.tu.functions.iter().filter(|f| f.name == function) {
            if !printed.insert((f.def_file.clone(), f.name.clone())) {
                continue;
            }
            if json {
                out.push_str(&dump::json(f, &loaded.tu)?);
            } else {
                out.push_str(&dump::function(f, &loaded.tu));
            }
        }
    }
    if out.is_empty() {
        bail!("no function named `{function}` is defined in the selected files");
    }
    Ok(out)
}

fn run_equiv(a: EquivArgs) -> Result<String> {
    let entries = compdb::load(&a.compile_commands)?;
    let (picked, _) = with_beside(&entries, &a.select, &a.with)?;
    equiv::run(
        &refs(&picked),
        &equiv::Options {
            c_project: a.c_project,
            rust_lean: a.rust_lean,
            out: a.out.unwrap_or_else(|| a.lake_dir.clone()),
            lake_dir: a.lake_dir,
            prove: a.prove,
            jobs: a.jobs,
            no_cache: a.no_cache,
            only: a.only,
            keep: a.keep,
        },
    )
}

/// Writes `text` to stdout. A closed pipe is an error to report, not a
/// panic, which is what `print!` does.
fn write_stdout(text: &str) -> Result<()> {
    use std::io::Write as _;
    let mut out = std::io::stdout().lock();
    out.write_all(text.as_bytes())
        .and_then(|()| out.flush())
        .context("writing to stdout")
}

fn main() -> ExitCode {
    match run(Cli::parse()).and_then(|out| write_stdout(&out)) {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            use std::io::Write as _;
            // Nothing is left to report a failure to stderr to.
            let _ = writeln!(std::io::stderr(), "achates: {e:#}");
            ExitCode::FAILURE
        }
    }
}

/// Ends a run of the tests that hangs, which would else look like a slow
/// one: the whole run takes about two minutes. `cargo test` starts the tests
/// by name, this one first, and a run that ends in time takes the thread
/// with it.
#[cfg(test)]
#[test]
fn a_run_of_the_tests_ends() {
    std::thread::spawn(|| {
        std::thread::sleep(std::time::Duration::from_secs(400));
        let _ = std::io::Write::write_all(
            &mut std::io::stderr(),
            b"a test hangs: the run took 400 seconds\n",
        );
        std::process::abort();
    });
}
