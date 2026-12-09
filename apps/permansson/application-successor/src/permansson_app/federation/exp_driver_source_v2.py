"""Receiver-owned source for the prebuilt validated-real scalar adapter.

Provisioning compiles this against the exact E2 validated-real source before a
run. Request execution never builds or fetches dependencies. The runtime binds
these literal bytes, the selected upstream source blobs and the ELF separately.
"""

SOURCE = r'''use std::io::{self, Read};
use riemann_encabulator_validated_real::{Interval, Rational128};

fn rational(value: Rational128) -> String {
    if value.denominator() == 1 { value.numerator().to_string() }
    else { format!("{}/{}", value.numerator(), value.denominator()) }
}

fn run() -> Result<(), String> {
    let mut input = String::new();
    io::stdin().take(513).read_to_string(&mut input).map_err(|e| e.to_string())?;
    if input.len() > 512 { return Err("input capacity".into()); }
    let words: Vec<&str> = input.split_whitespace().collect();
    if words.len() != 5 { return Err("five literal fields required".into()); }
    let parse = |text: &str| text.parse::<i128>().map_err(|_| "integer field".to_string());
    let lower = Rational128::new(parse(words[0])?, parse(words[1])?).map_err(|e| format!("{e:?}"))?;
    let upper = Rational128::new(parse(words[2])?, parse(words[3])?).map_err(|e| format!("{e:?}"))?;
    let terms = words[4].parse::<u16>().map_err(|_| "term count".to_string())?;
    if terms > 64 { return Err("selected term capacity".into()); }
    let result = Interval::new(lower, upper).and_then(|input| input.exp(terms)).map_err(|e| format!("{e:?}"))?;
    let (left, right) = result.endpoints();
    println!("{} {}", rational(left), rational(right));
    Ok(())
}

fn main() {
    if let Err(error) = run() { eprintln!("native exp failure: {error}"); std::process::exit(1); }
}
'''


def source_bytes():
    return SOURCE.encode("ascii")
