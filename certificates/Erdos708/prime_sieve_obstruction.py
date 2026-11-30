"""Verify a finite obstruction to single-versus-double prime occurrence transfer."""

from math import isqrt


def main():
    length = 262145
    cutoff = 5051
    half = length // 2
    is_prime = bytearray(b"\x01") * (length + 1)
    is_prime[:2] = b"\x00\x00"
    for p in range(2, isqrt(length) + 1):
        if is_prime[p]:
            is_prime[p * p :: p] = bytes((length - p * p) // p + 1)
    primes = [p for p in range(2, length + 1) if is_prime[p]]

    positive = {1} | {p for p in primes if cutoff < p <= half}
    offsets = positive | {-p for p in positive}
    prefix_single = 1
    for p in primes:
        power = p
        while power <= length:
            prefix_single += 1
            power *= p

    if len(offsets) != 23152 or prefix_single != 23151:
        raise ValueError("The recorded counts changed")
    for p in primes:
        if p > len(offsets):
            break
        if len({offset % p for offset in offsets}) == p:
            raise ValueError(f"Offsets occupy every residue class modulo {p}")

    print(f"Admissible offsets {len(offsets)}, prefix one or prime powers {prefix_single}")


if __name__ == "__main__":
    main()
