# Exact Optimality, Finite Attainment, and Minimum Cardinality for p = 7

Authors:

- Pawel Kalczynski
- Zvi Drezner
- Jack Brimberg

## Mathematical results

Let Q = [0,1]^2 and let rho_7(V) denote the optimal
Euclidean seven-center radius for demand set V, with
facility locations in Q.

This repository establishes:

1. Exact global area optimum:

       R7 = (sqrt(7) - 1)/6

2. Finite attainment by an explicit set of 16 demand points.

3. Global minimum attaining cardinality:

       n7 = 16

4. Every demand set of cardinality at most 15 satisfies:

       rho_7(V) <= 1371/5000 < R7

The exact optimal radius is approximately
0.274291885177432.

An additional independent rational certificate establishes
the stronger universal 15-point bound 137/500 = 0.2740.

## Mathematical proofs

- `proof/exact_attainment.tex`

  Self-contained algebraic, geometric, and combinatorial
  proof of exact global optimality and finite attainment.

  The lower bound uses an explicit 16-point demand set
  and an exact clique-partition obstruction.

- `proof/minimum_cardinality.tex`

  Proof that every demand set of at most 15 points
  has a strictly smaller seven-center radius.

  The proof uses 16 rational facility layouts and
  continuous coverage by every pair of layouts.

## Formal Lean verification

The authoritative formal proof is `P7Minimality.lean`.

| Declaration | Result |
|---|---|
| `P7.checkBox_sound` | Soundness of the dyadic geometric checker |
| `P7.certificate` | All 120 pairwise covering checks succeed |
| `P7.two_layouts_cover` | Continuous coverage by each layout pair |
| `P7.every_fifteen_points` | Universal covering bound for arbitrary sets of at most 15 points |
| `P7.covered_iff_distance` | Equivalence to the squared Euclidean distance inequality |
| `P7.rational_bound_strict` | Strict separation from the exact area optimum |
| `P7.seven_facilities` | Each layout contains seven facilities |

The finite certificate is evaluated using `decide +kernel`.

All seven declarations have been audited and depend
exclusively on subsets of the standard axioms:

- `propext`
- `Classical.choice`
- `Quot.sound`

No native-computation axioms are required.

### Scope of formal verification

Lean formally verifies the universal 15-point covering
bound and its strict separation from the exact radius.

The exact global area optimum and attainment by the
specified 16-point set are established by the separate
mathematical proof in `proof/exact_attainment.tex`.

The repository does not claim that this entire separate
proof has been formalized in Lean.

## Independent exact verification programs

All Python programs use only the Python standard library.

| Program | Result |
|---|---|
| `certificates/verify_exact_attainment.py` | Exact algebraic distance comparisons and minimum clique-partition cardinality |
| `certificates/verify_dyadic_python.py` | Integer verification of all 120 pairwise covering certificates |
| `certificates/verify_min_cardinality_simple.py` | Exact rational Voronoi verification at radius 1371/5000 |
| `certificates/verify_min_cardinality_strong.py` | Stronger independent certificate at radius 137/500 |

The exact attainment checker verifies all 120 pairwise
distance comparisons among the 16 demand points and
establishes a minimum clique-partition cardinality of 8.

The dyadic checker verifies all 120 layout pairs, with
9,156 terminal boxes and maximum subdivision depth 10.

The simple Voronoi certificate establishes the exact
maximum squared pair-union covering radius:

    481/6400

The stronger certificate establishes:

    1557154782812569/20741760400000000

The stronger certificate is independent of the Lean
development and is not required for minimum cardinality.

## Reproduction

Requirements:

- Linux or a compatible Unix-like environment
- Git
- Elan
- Python 3
- GNU coreutils and GNU time
- Network access for initial dependency installation
- Sufficient memory for Lean and Mathlib

Lean and Mathlib are pinned to v4.37.0-rc1.
Exact dependency revisions are recorded in
`lake-manifest.json`.

Clone the repository and execute:

    ./verify.sh

The script:

1. Checks SHA-256 integrity.
2. Installs pinned dependencies.
3. Confirms dependency Git revisions.
4. Builds the Lean formal proof.
5. Audits all seven theorem dependencies.
6. Executes all four exact Python certificates.
7. Compares results with the reference outputs.
8. Rechecks SHA-256 integrity.

Only elapsed-time lines are excluded from deterministic
output comparisons.

No commercial optimization solver, external certificate
generator, or AI service is required.

The mathematical LaTeX proofs can be read independently.
A LaTeX installation is optional for compiling them and
is not required by verify.sh.

## Recorded verification

Development verification was completed using
Lean v4.37.0-rc1 and Python 3.11.11 on Linux x86_64.

Observed results:

- Dependency revisions: PASS (9/9)
- Lean kernel-only build: PASS
- Standard axiom audit: PASS (7/7)
- Independent Python certificates: PASS (4/4)

The kernel-only build required approximately 31 seconds
after dependencies were installed, with peak resident
memory of approximately 7.7 GiB on the development machine.

Runtime and memory consumption may vary across systems.

Independent clean-room verification of the baseline commit has passed.

## Artifact provenance

The original certificate packages were preserved.
Their SHA-256 hashes and original computational outputs
are recorded in `verification/original/`.

The authoritative Lean proof was migrated to the pinned
toolchain and its original native evaluation was replaced
with kernel-only evaluation.

The resulting proof was successfully compiled and audited.

## Integrity

`SHA256SUMS.txt` records the hashes of the authoritative
proof sources, verification programs, pinned configuration,
documentation, and deterministic reference outputs.

## Publication authors, citation and licensing

Pawel Kalczynski and Zvi Drezner — College of Business and Economics,
California State University-Fullerton, Fullerton, CA 92834, USA;
Jack Brimberg — Dept. of Mathematics & Computer Science,
Royal Military College of Canada, Kingston, ON, Canada.

Please use [CITATION.cff](CITATION.cff) to cite this repository.
Original software and formal proof sources are licensed under
[Apache-2.0](LICENSE); original mathematical documentation under
[CC BY 4.0](LICENSE-DOCS), subject to the scope and third-party exclusions
in [NOTICE](NOTICE).

The reported clean-room verification of the baseline commit passed; see [PROVENANCE.md](PROVENANCE.md). This is proof reverification, not a claim of complete historical certificate regeneration or independent referee review.
