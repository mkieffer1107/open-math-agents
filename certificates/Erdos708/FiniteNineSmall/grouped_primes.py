"""Find interval-independent covers using groups of prime multiples."""

from itertools import combinations
from sys import stdin


def prime_demands(values):
    remaining = list(values)
    result = {}
    for p in range(2, max(values) + 1):
        count = 0
        for i, original in enumerate(remaining):
            while original % p == 0:
                original //= p
                count += 1
            remaining[i] = original
        if count:
            result[p] = count
    return result


def separate_cost(m, p, d):
    powers = []
    power = p
    while power <= m:
        powers.append(m // power)
        power *= p
    return next(t for t in range(1, m + 1) if sum(min(t, b) for b in powers) >= d)


def menu(m, p, q, slots, demand):
    out = {(0, 0, 0)}
    powers = [1, q]
    while p * powers[-1] * q <= m:
        powers.append(powers[-1] * q)

    def add(count, total, maximum, last):
        if count == slots:
            return
        for e in range(1, last + 1):
            if total + e > demand or (count + 1) * p * powers[e] > m:
                break
            peak = maximum or e
            out.add((count + 1, total + e, peak))
            add(count + 1, total + e, peak, e)

    add(0, 0, 0, len(powers) - 1)
    return tuple(sorted(out))


def allocations(m, groups, q, demand):
    menus = [menu(m, p, q, slots, demand) for p, slots in groups]
    found = set()

    def collect(picked, remaining):
        if len(picked) == len(groups):
            if remaining == 0:
                maximum = max(item[1] for item in picked)
                caps = sorted((item[2] for item in picked), reverse=True)
                second = caps[1] if len(caps) > 1 else 0
                required = (demand - maximum + second - 1) // second if second else 0
                found.add((tuple(item[0] for item in picked), q**second, required))
            return
        for item in menus[len(picked)]:
            if item[1] <= remaining:
                collect(picked + (item,), remaining - item[1])

    collect((), demand)
    return tuple(sorted(found))


def covered_by_groups(m, values):
    demand = prime_demands(values)
    separate = {p: separate_cost(m, p, d) for p, d in demand.items()}
    offers = [p for p, d in demand.items() if p >= 7 and d <= m // p]
    for r in range(len(offers), 0, -1):
        for chosen in combinations(offers, r):
            groups = tuple((p, demand[p]) for p in chosen)
            total = sum(d for _, d in groups)
            if total > 12:
                continue
            outside = [p for p in demand if p not in chosen]
            need = total + sum(separate[p] for p in outside) - 12
            if need <= 0:
                return True
            available = {q: allocations(m, groups, q, demand[q]) for q in outside if q < m // min(chosen) + 1}
            possible = [q for q in available if available[q]]
            for s in range(1, len(possible) + 1):
                for small in combinations(possible, s):
                    if sum(separate[q] for q in small) < need:
                        continue

                    def finish(i, used, repair_factor, repairs):
                        if i == len(small):
                            if repairs == 0:
                                return True
                            if repair_factor > m:
                                return False
                            occupied = sum(min(slots, (m + p * repair_factor - 1) // (p * repair_factor))
                                           for p, slots in groups)
                            return m // repair_factor - occupied >= repairs
                        for costs, factor, required in available[small[i]]:
                            new = tuple(a + b for a, b in zip(used, costs))
                            if all(n <= slots for n, (_, slots) in zip(new, groups)):
                                if finish(i + 1, new, repair_factor * factor, max(repairs, required)):
                                    return True
                        return False

                    if finish(0, (0,) * r, 1, 0):
                        return True
    return False


def main():
    checked = 0
    left = 0
    for line in stdin:
        if not line.startswith("Remaining "):
            continue
        maximum, *inputs = map(int, line.split()[1:])
        checked += 1
        if not covered_by_groups(maximum, inputs):
            print(line.rstrip(), flush=True)
            left += 1
    print(f"{checked} candidates, {left} need other analysis")


if __name__ == "__main__":
    main()
