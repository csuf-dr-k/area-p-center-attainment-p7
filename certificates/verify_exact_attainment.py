"""Exact algebraic and combinatorial audit of the p=7 attaining witness.

All comparisons use integer arithmetic in Q(sqrt(7)).
No floating-point arithmetic or third-party packages are required.

The continuous square-covering argument is provided separately
in proof/exact_attainment.tex.
"""

from itertools import combinations
from collections import Counter
from functools import lru_cache


# Represent a + b*sqrt(7) by the integer pair (a,b).

def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def sub(x, y):
    return x[0] - y[0], x[1] - y[1]


def mul(x, y):
    return (
        x[0]*y[0] + 7*x[1]*y[1],
        x[0]*y[1] + x[1]*y[0],
    )


def sign(z):
    a, b = z

    if a == 0:
        return (b > 0) - (b < 0)

    if b == 0 or (a > 0) == (b > 0):
        return (a > 0) - (a < 0)

    d = a*a - 7*b*b

    return ((d > 0) - (d < 0))*((a > 0) - (a < 0))


# All demand coordinates are scaled by 6.
# a = (4-sqrt(7))/3 and b = a/2 before scaling.

zero = (0, 0)
one = (6, 0)
half = (3, 0)

a = (8, -2)
b = (4, -1)

a1 = sub(one, a)
b1 = sub(one, b)

C = [
    (zero, zero),
    (zero, one),
    (one, zero),
    (one, one),
]

S = [
    (zero, a),
    (zero, a1),
    (one, a),
    (one, a1),
    (a, zero),
    (a1, zero),
    (a, one),
    (a1, one),
]

I = [
    (b, half),
    (b1, half),
    (half, b),
    (half, b1),
]

V = C + S + I

assert len(V) == len(set(V)) == 16

for point in V:
    for coordinate in point:
        assert sign(coordinate) >= 0
        assert sign(sub(one, coordinate)) >= 0

print("PASS: 16 distinct demand points in the unit square")

# Scaled squared threshold:
# (6*2*r)^2 = (2*sqrt(7)-2)^2 = 32-8*sqrt(7).

threshold = (32, -8)

classes = "CCCCSSSSSSSSIIII"

adj = [0]*16
counts = Counter()

for u, v in combinations(range(16), 2):
    dx, dy = [
        sub(x, y)
        for x, y in zip(V[u], V[v])
    ]

    distance_squared = add(
        mul(dx, dx),
        mul(dy, dy),
    )

    comparison = sign(
        sub(distance_squared, threshold)
    )

    counts[classes[u]+classes[v], comparison] += 1

    if comparison < 0:
        adj[u] |= 1 << v
        adj[v] |= 1 << u

expected = {
    "CC": (0, 0, 6),
    "CS": (8, 8, 16),
    "CI": (0, 8, 8),
    "SS": (4, 0, 24),
    "SI": (8, 8, 16),
    "II": (4, 2, 0),
}

print("Pair class | Below | Equal | Above")

for category, target in expected.items():
    actual = tuple(
        counts[category, k] for k in (-1, 0, 1)
    )

    assert actual == target

    print(category, *actual, sep=" | ")

totals = tuple(
    sum(counts[category, k] for category in expected)
    for k in (-1, 0, 1)
)

assert totals == (24, 26, 70)
assert sum(totals) == 120

print("TOTAL", *totals, sep=" | ")
print("PASS: all 120 exact distance comparisons")

# Enumerate all cliques of sizes 1 through 4.
# The absence of a four-clique rules out every larger clique.

cliques = [[] for _ in V]
triangles = []

for k in range(1, 5):
    for vertices in combinations(range(16), k):

        is_clique = all(
            adj[u] & (1 << v)
            for u, v in combinations(vertices, 2)
        )

        if not is_clique:
            continue

        assert k < 4, "Unexpected four-clique"

        if k == 3:
            triangles.append(vertices)

        mask = sum(1 << u for u in vertices)

        for u in vertices:
            cliques[u].append(mask)

assert triangles == [
    (4, 5, 12),
    (6, 7, 13),
    (8, 9, 14),
    (10, 11, 15),
]

print("PASS: exactly four mutually disjoint side triangles")
print("PASS: no clique of cardinality four or greater")

# Exact dynamic programming over subsets of the 16 vertices.
# Every clique partition must contain one clique containing
# the lowest-index remaining vertex.

@lru_cache(None)
def minimum_partition(mask):
    if not mask:
        return 0

    u = (mask & -mask).bit_length() - 1

    return 1 + min(
        minimum_partition(mask ^ clique)
        for clique in cliques[u]
        if mask & clique == clique
    )


minimum = minimum_partition((1 << 16) - 1)

assert minimum == 8

print("EXACT minimum clique-partition cardinality = 8")
print("PASS: seven disks of radius strictly below R7 cannot cover V")

# Audit the algebraic identities used in the continuous upper bound.
# Here r and q are represented after multiplication by 12.

r12 = (-2, 2)
q12 = (4, -1)

assert add(r12, add(q12, q12)) == (6, 0)

assert mul(r12, r12) == add(
    (9, 0),
    mul(q12, q12),
)

assert sign(sub(r12, (3, 0))) > 0

print("PASS: exact identities for the continuous covering proof")
print("EXACT ATTAINMENT AUDIT: PASS")
