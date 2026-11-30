use std::collections::BTreeMap;
use std::env;
use std::fs;

const N: usize = 134;

fn main() {
    let file = env::args_os().nth(1).expect("supply the coloring edge list");
    let data = fs::read_to_string(file).expect("could not read edge list");
    let mut adjacent = [[0u64; 3]; N];
    let mut edges = 0;
    for (line_index, line) in data.lines().enumerate() {
        let mut fields = line.split_ascii_whitespace();
        let mut next = || fields.next().and_then(|s| s.parse::<usize>().ok()).expect("expected an endpoint");
        let u = next();
        let v = next();
        assert!(fields.next().is_none() && u < v && v < N, "invalid edge on line {}", line_index + 1);
        let bit = 1u64 << (v % 64);
        assert_eq!(adjacent[u][v / 64] & bit, 0, "repeated edge");
        adjacent[u][v / 64] |= bit;
        adjacent[v][u / 64] |= 1u64 << (u % 64);
        edges += 1;
    }
    let mut degrees = BTreeMap::new();
    let mut pairs = [0; 2];
    for (u, neighbors) in adjacent.iter().enumerate() {
        let degree: u32 = neighbors.iter().map(|word| word.count_ones()).sum();
        assert!(degree >= 11, "vertex {u} has degree {degree}");
        *degrees.entry(degree).or_insert(0usize) += 1;
        for (v, earlier) in adjacent[..u].iter().enumerate() {
            let common: u32 = neighbors.iter().zip(earlier).map(|(&a, &b)| (a & b).count_ones()).sum();
            assert!(common <= 1, "vertices {v} and {u} have {common} common neighbors");
            pairs[common as usize] += 1;
        }
    }
    assert_eq!(pairs.iter().sum::<usize>(), N * (N - 1) / 2);
    println!("vertices={N} edges={edges} degrees={degrees:?}");
    println!("pairs_with_zero={} pairs_with_one={} pairs_checked={} max_blue_degree={}",
             pairs[0], pairs[1], pairs[0] + pairs[1], (N - 1) as u32 - degrees.keys().next().unwrap());
}
