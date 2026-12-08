// Receiver executable. Link each operation to its explicitly selected provider.
use big::Arithmetic;
use std::fmt::Debug;
use std::io::{self, Read};
use v1::{matrix::RationalMatrix, rational::Rational};
use v2::wide::Rational128;

fn failure(e: impl Debug) -> String {
    format!("{e:?}")
}

fn parts(s: &str) -> (&str, &str) {
    s.split_once('/').unwrap_or((s, "1"))
}

fn multiply<T: Clone>(
    a: &[T],
    b: &[T],
    dims: [usize; 3],
    zero: T,
    mut add_product: impl FnMut(&T, &T, &T) -> Result<T, String>,
) -> Result<Vec<T>, String> {
    let [m, k, n] = dims;
    let mut out = vec![zero; m * n];
    for i in 0..m {
        for j in 0..n {
            for l in 0..k {
                out[i * n + j] = add_product(&out[i * n + j], &a[i * k + l], &b[l * n + j])?;
            }
        }
    }
    Ok(out)
}

fn render(n: i128, d: i128) -> String {
    if d == 1 {
        n.to_string()
    } else {
        format!("{n}/{d}")
    }
}

fn run(input: &str) -> Result<Vec<String>, String> {
    let mut args = input.split_ascii_whitespace();
    let profile = args.next().ok_or("missing profile")?;
    let mut dims = [0; 3];
    for dim in &mut dims {
        *dim = args
            .next()
            .ok_or("missing dimension")?
            .parse::<usize>()
            .map_err(failure)?;
        if !(1..=24).contains(dim) {
            return Err("invalid dimensions".into());
        }
    }
    let [m, k, n] = dims;
    let tokens: Vec<_> = args.map(parts).collect();
    if tokens.len() != m * k + k * n {
        return Err("invalid shape".into());
    }
    match profile {
        "i64" => {
            let data: Vec<_> = tokens
                .iter()
                .map(|(a, b)| {
                    Rational::new(a.parse().map_err(failure)?, b.parse().map_err(failure)?)
                        .map_err(failure)
                })
                .collect::<Result<_, String>>()?;
            let (a, b) = data.split_at(m * k);
            let mut out = vec![Rational::ZERO; m * n];
            RationalMatrix::new(m, k, a)
                .map_err(failure)?
                .mul_into(RationalMatrix::new(k, n, b).map_err(failure)?, &mut out)
                .map_err(failure)?;
            Ok(out
                .iter()
                .map(|q| render(q.numerator().into(), q.denominator().into()))
                .collect())
        }
        "i128" | "i128-to-i64" => {
            let data: Vec<_> = tokens
                .iter()
                .map(|(a, b)| {
                    Rational128::new(a.parse().map_err(failure)?, b.parse().map_err(failure)?)
                        .map_err(failure)
                })
                .collect::<Result<_, String>>()?;
            let (a, b) = data.split_at(m * k);
            let out = multiply(a, b, dims, Rational128::ZERO, |sum, x, y| {
                sum.checked_add(x.checked_mul(*y).map_err(failure)?)
                    .map_err(failure)
            })?;
            if profile == "i128-to-i64" {
                return out
                    .iter()
                    .map(|q| {
                        let value = q.try_into_rational().map_err(failure)?;
                        Ok(render(value.numerator().into(), value.denominator().into()))
                    })
                    .collect();
            }
            Ok(out
                .iter()
                .map(|q| render(q.numerator(), q.denominator()))
                .collect())
        }
        "metered" => {
            let mut meter = Arithmetic::new(512)
                .map_err(failure)?
                .with_work_limit(32000);
            let mut data = Vec::new();
            for (a, b) in tokens {
                let num = meter.parse_integer(a).map_err(failure)?;
                let den = meter.parse_integer(b).map_err(failure)?;
                data.push(meter.rational(num, den).map_err(failure)?);
            }
            let (a, b) = data.split_at(m * k);
            let zero = meter.rational(0.into(), 1.into()).map_err(failure)?;
            let out = multiply(a, b, dims, zero, |sum, x, y| {
                let prod = meter.multiply_rational(x, y).map_err(failure)?;
                meter.add_rational(sum, &prod).map_err(failure)
            })?;
            Ok(out.iter().map(|q| q.to_string()).collect())
        }
        _ => Err("unknown profile".into()),
    }
}

fn main() {
    let mut input = String::new();
    if io::stdin()
        .take(1_048_577)
        .read_to_string(&mut input)
        .is_err()
        || input.len() > 1_048_576
    {
        eprintln!("wire limit");
        std::process::exit(2);
    }
    match run(&input) {
        Ok(values) => println!("{}", values.join(" ")),
        Err(e) => {
            eprintln!("{e}");
            std::process::exit(1);
        }
    }
}
