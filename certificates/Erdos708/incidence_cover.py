"""Construct an interval cover with at most n plus the incidence cycle rank sites."""
from collections import deque
from math import prod


def prime_powers(n):
    factors = {}
    p = 2
    while p*p <= n:
        while n % p == 0:
            factors[p] = factors.get(p, 1)*p
            n //= p
        p = 3 if p == 2 else p+2
    if n > 1:
        factors[n] = n
    return factors


def extend_matching(powers, matching, first, end):
    """Augment in the nested divisibility neighborhoods; keep all occupied sites."""
    used = set(matching.values())
    count = len(powers)
    anchors = tuple(matching)
    choices = []
    for power in powers:
        start = first + (-first) % power
        slots = set(range(start, min(end, start+power*count), power))
        slots.update(site for site in anchors if site % power == 0)
        choices.append(sorted(slots))
    for token in range(count):
        if token in used:
            continue
        previous = {}
        queue = deque([token])
        visited = {token}
        finish = None
        while queue and finish is None:
            i = queue.popleft()
            for site in choices[i]:
                if site in previous:
                    continue
                previous[site] = i
                if site not in matching:
                    finish = site
                    break
                other = matching[site]
                if other not in visited:
                    visited.add(other)
                    queue.append(other)
        if finish is None:
            raise ArithmeticError("No augmenting path found")
        by_token = {i: site for site, i in matching.items()}
        while finish is not None:
            i = previous[finish]
            matching[finish] = i
            finish = by_token.get(i)
        used.add(token)
    return set(matching)


def cover(numbers, first):
    """Return (selected sites, proven bound) for a nonempty set and a positive interval."""
    numbers = tuple(numbers)
    if not numbers or first < 1 or min(numbers) < 2 or len(set(numbers)) != len(numbers):
        raise ValueError("Use distinct integers at least two and a positive interval start")
    end = first+max(numbers)
    groups = {}
    parent = {}
    def root(x):
        parent.setdefault(x, x)
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    edge_count = forest_count = 0
    for i, n in enumerate(numbers):
        anchor = first + (-first) % n
        for p, power in prime_powers(n).items():
            powers, assigned = groups.setdefault(p, ([], {}))
            a, b = root(("input", i)), root(("prime", p))
            if a != b:
                parent[a] = b
                assigned.setdefault(anchor, len(powers))
                forest_count += 1
            powers.append(power)
            edge_count += 1
    sites = set()
    for powers, assigned in groups.values():
        sites.update(extend_matching(powers, assigned, first, end))
    bound = len(numbers) + edge_count - forest_count
    if len(sites) > bound or prod(sites) % prod(numbers):
        raise ArithmeticError("Product-cover verification failed")
    return sorted(sites), bound
