"""Direct basis-state audit of Periods p. 1. CPython 3.11+, no project imports.

The gates, encoder and decoder in this example are permutations or basis
injections with no complex phases. For each fixed bath word b, check

    |a> |b>  ->  |a> |w(b)>

after decoding, with the same discarded word for every logical a. This also
checks every matrix unit |a><a'| for that b. The independent mixed exterior
is the uniform mixture of these basis words. This is a finite check of the
printed encoder, separate from the Lean proof and the Weyl-label argument.
"""
from itertools import product


def inverse(p, w):
    a, b, c, d = w
    t = pow(a*d - b*c, -1, p)
    return tuple(x*t % p for x in (d, -b, -c, a))


def layers(p, n, wrong=False):
    # One-based forward time. Work backwards solely to select whole gates
    # in the causal past of the receiver. Never discard part of a gate.
    h = pow(2, -1, p)
    G = (h, -h, -h, 3*h)
    H = (2, 4, 4, 6)
    needed = set(range(-n, 3-n))
    schedule = []
    for t in range(n, 0, -1):
        w = (H, G, G)[(t-1) % 3]
        matrix = w if wrong else inverse(p, w)
        assert all(x % p for x in matrix)
        lefts = sorted({s - (s+t) % 2 for s in needed})
        needed = {s+k for s in lefts for k in (0, 1)}
        schedule.append((matrix, lefts))
    assert needed == set(range(1-2*n, 3))
    return schedule[::-1]


def decode(p, n, state):
    h = pow(2, -1, p)
    x, z = [((1, 1, 2), (h, -3*h, 1)),
            ((1, -h, h), (2, 3, 1)),
            ((1, 1, -1), (-1, 3, 1))][n % 3]
    assert sum(a*b for a, b in zip(x, z)) % p == 1
    v = tuple(state.pop(i) for i in range(-n, 3-n))
    logical = sum(a*b for a, b in zip(v, z)) % p
    work = tuple((v[j]-x[j]*v[0]) % p for j in (1, 2))
    return logical, (work, tuple(sorted(state.items())))


def forward(p, n, schedule, a, bath):
    state = dict(zip(range(1-2*n, 0), bath, strict=True))
    state.update({0: a, 1: a, 2: 2*a % p})
    for (u, v, w, x), starts in schedule:
        for i in starts:
            s, t = state[i], state[i+1]
            state[i], state[i+1] = (u*s+v*t) % p, (w*s+x*t) % p
    return decode(p, n, state)


def check(p, n, exhaustive):
    schedule = layers(p, n)
    m = 2*n-1
    if exhaustive:
        baths = product(range(p), repeat=m)
    else:
        # All maps here are linear over F_p. Zero and unit columns also
        # check the circuit at greater depths without listing every bath.
        baths = [(0,)*m] + [tuple(int(i == j) for i in range(m)) for j in range(m)]
    tested = 0
    for bath in baths:
        pairs = [forward(p, n, schedule, a, bath) for a in range(p)]
        assert all(result == (a, pairs[0][1]) for a, result in enumerate(pairs)), (p, n, bath)
        tested += 1
    assert tested == (p**m if exhaustive else m+1)
    return tested


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    for n in range(1, 5):
        count = check(5, n, True)
        print("p=5, depth", n, "all", count, "bath words and", count*25, "matrix units with bath")
    total = sum(check(p, n, False) for p in (5, 7, 11, 13, 17) for n in range(1, 13))
    print("Linear input checks at five primes through depth 12, bath tests", total)
    wrong = layers(5, 1, wrong=True)
    base = forward(5, 1, wrong, 0, (0,))
    assert forward(5, 1, wrong, 1, (0,)) != (1, base[1])
    print("Negative control passed. Using W instead of its inverse breaks the test.")
