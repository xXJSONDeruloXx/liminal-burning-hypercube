# Persistent liminal burning on the hypercube

[Lean proof](Liminal/Main.lean) · [Proof guide](FORMALIZATION.md) · [Read the paper](hypercube.pdf) · [LaTeX source](hypercube.tex) · [Python verifier](verify.py) · [Expected output](verification.txt)

**Research draft · 16 December 2026 · Open for independent review**

How long can one player delay the spread of fire on a hypercube if the other player gets exponentially many choices each round?

The board consists of all binary strings of length $n$. Each round, fire spreads one bit flip from every burning vertex. The delaying player reveals $k$ fresh, unburned vertices, or all that remain if fewer are available. The other player ignites one revealed, unburned vertex. **Earlier reveals stay eligible** until they burn.

## Machine-checked result

Lean proves the leading term in Theorem 3 for the persistent game above. For every $\varepsilon>0$ there is one dimension threshold that works for **all** $1\le k\le 2^n$. Beyond that threshold,

$
\left|\frac{B(n,k)}{n} - F\left(\frac{\log_2 k}{n}\right)\right| < \varepsilon.
$

The [uniform theorem](Liminal/Main.lean) also gives a [limit theorem](Liminal/Limit.lean) when the exponential growth rate of the capacity converges. The [proof guide](FORMALIZATION.md) explains how the game is encoded and where the proof differs from the paper. The stronger error rates, exact finite theorem and numerical values in the PDF remain outside the formal proof.

## Stronger estimates in the draft

[Bonato, Marbach, Marcoux and Mishura](https://doi.org/10.1016/j.disc.2026.115198) asked for tighter bounds in Section 6 of *Between burning and cooling: liminal burning on graphs*. Theorem 3 of this draft proposes a uniform asymptotic formula for the duration $B(n,k)$ under optimal play. With $h=(\log_2 k)/n$ it gives

$$
B(n,k) = n F(h) + O(n^{3/5}).
$$

Equation (1) on page 4 defines $F$ by an optimization over five real numbers. For example, when the number of new choices is approximately the square root of the number of vertices, the proposed limit of the duration divided by the dimension is $0.860540592829919\ldots$.

| Growth rate of the number of reveals | Proposed limiting duration divided by $n$ |
| --- | ---: |
| $2^{n/4}$ | 0.941694 |
| $2^{n/2}$ | 0.860541 |
| $2^{3n/4}$ | 0.755117 |
| $2^{9n/10}$ | 0.664624 |

## What needs review

Open an [issue](https://github.com/xXJSONDeruloXx/liminal-burning-hypercube/issues) with a page number, counterexample, or earlier reference. The most useful checks are the following.

1. **Upper bound, pages 4–5 and 9.** Does the reduction to two coordinate blocks, followed by the minimax covering argument, account for every legal reveal strategy?
2. **Lower bound, pages 6–7.** Do the rounding and concentration estimates guarantee enough fresh vertices against every reply, including ignitions saved from earlier rounds?
3. **Prior work.** Is there an earlier formula for exponentially growing capacities under persistent eligibility?

Pages 1–3 give a separate exact construction for $n \ge 7$ and $2 \le k \le n+1$. Earlier work includes [a fixed-capacity proof](https://the-omega-institute.github.io/trureturing-mdbook/Blueprint/D5/S3/Combinatorics/Graph/Hypercube/LiminalBurningFixedCapacity.html), [a stronger threshold reported for large dimensions](https://github.com/FlareZ123/sniper/tree/main/problems/liminal-hypercube-conjecture), and [a bound covering all eight examples with three or four reveals in dimensions 7–10](https://github.com/budnitzjacob-design/portfolio/commit/c034660e3f5a70d19aeb22e8920d1ca5efe32d5f). No priority claim is made for those cases.

## Reproduce the Lean proof

With Elan and Python 3 installed, run the following from the repository root. The first command retrieves precompiled mathlib dependencies.

```sh
lake exe cache get
python3 check_lean.py
```

The project pins Lean and mathlib to v4.24.0. The script builds the proof and checks the axiom reports in [Audit.lean](Audit.lean). The same proof can be checked directly with `lake build` followed by `lake env lean Audit.lean`.

## Reproduce the separate computational checks

Run from the repository root with Python 3.10 or later. Only the standard library is needed.

```sh
python3 verify.py
```

The full run takes a few minutes. It enumerates 68,207,808 reply histories against the specified delaying strategy for 34 parameter pairs, checks the finite upper-bound argument up to coordinate symmetries, and tests the antichains for ground sets of sizes 6 through 40.

For a quick check of the four numerical intervals and the independent root bracket, run

```sh
python3 -c "import verify as v; [v.check_enclosure(*w) for w in v.WITNESSES]; v.check_constant()"
```

The numerical certificates bound the optimization using rational arithmetic. Lean separately relates the five-variable optimization to the game. Checking the numerical enclosures still requires the Python verifier.

## Build the paper

With TeX Live and the packages listed in the source, run twice to resolve references.

```sh
pdflatex -halt-on-error hypercube.tex
pdflatex -halt-on-error hypercube.tex
```

## Origin and review status

OpenAI Codex selected the problem in response to a human request, developed the proposed proofs, wrote the manuscript, verifier and Lean formalization, and ran the checks. The draft has not undergone independent human review or journal peer review. Correctness and priority remain open to scrutiny.
