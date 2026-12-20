//! Print the entries of one environment extension as raw objects.
//!
//!     cargo run --example objects -- Foo.olean Lean.docStringExt 4

use olean_export::Module;
use std::error::Error;

fn main() -> Result<(), Box<dyn Error>> {
    let mut args = std::env::args().skip(1);
    let path = args
        .next()
        .ok_or("usage: objects FILE [EXTENSION] [DEPTH]")?;
    let module = Module::open(path.as_ref())?;
    let Some(name) = args.next() else {
        for (name, entries) in module.extensions()? {
            println!("{:>8}  {name}", entries.len()?);
        }
        return Ok(());
    };
    let depth = args.next().map_or(Ok(4), |d| d.parse())?;
    let entries = module.extension(&name)?.ok_or("no such extension")?;
    print!("{}", entries.tree(depth)?);
    Ok(())
}
