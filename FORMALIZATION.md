# What Lean proves

The entry point is [uniform_asymptotic](Liminal/Main.lean). With $h=(\log_2 k)/n$, it proves

$$
B(n,k)=nF(h)+o(n)
\qquad\text{uniformly for }1\le k\le 2^n.
$$

The quantifier order matters. Given any accuracy $\varepsilon>0$, one threshold $n_0$ works for every $n\ge n_0$ and every legal capacity at that dimension. The capacity can vary arbitrarily with $n$.

[limit_of_rate](Liminal/Limit.lean) also proves that $B(n,k_n)/n\to F(h_0)$ whenever $(\log_2 k_n)/n\to h_0$ and the capacities are legal. This covers both endpoints. The argument proves a modulus of continuity for $F$ directly.

## Definitions worth checking first

| Paper | Lean | Interpretation |
| --- | --- | --- |
| $Q_n$ | [Cube, hamming](Liminal/Game.lean) | Boolean words of length $n$, with distance equal to the number of differing positions |
| Propagation | [reached](Liminal/Game.lean) | By index $t$, a source lit at $i$ covers exactly the ball of radius $t-i$ |
| Reveal and ignition | [fresh, legal, win](Liminal/Game.lean) | Each legal menu has size $\min(k,\text{fresh count})$. The response may use any unburned vertex in the union of the menu and previous reveals |
| $B(n,k)$ | [duration, duration_spec](Liminal/Main.lean) | Least positive horizon at which the Arsonist can force completion. The proof establishes that this horizon is attainable |
| $h$ | [rate](Liminal/Menu.lean) | Natural log of $k$ divided by $n\log 2$ |
| $g$ | [cost](Liminal/Entropy.lean) | One minus binary entropy in bits, evaluated at $(1+x)/2$ |
| $F$ | [Block.feasible, Block.score, F](Liminal/Reduction.lean) | Equation (1) with a supremum. The proof uses arbitrarily close feasible points, so it does not need to select a maximizer |

Round one has index zero. A positive remaining horizon first tests whether the spread at the current index has already finished the game. Otherwise every legal menu must admit an eligible response that wins with one fewer round. At zero remaining rounds the final coverage test uses the previous index, preventing an extra spread.

## Proof of the upper bound

1. [Menu](Liminal/Menu.lean) bounds the joint entropy of any set of distinct vertices by the sum of the coordinate entropies. It compares the uniform law on the menu with the product of its marginals. Coordinates fixed throughout the menu are allowed.
2. [Entropy](Liminal/Entropy.lean) and [Reduction](Liminal/Reduction.lean) prove the convexity and two-block reduction. Splitting the coordinate distribution by a fractional weight and using root mean squares preserves the budgets while bounding the required products.
3. [Minimax](Liminal/Minimax.lean) and [Cover](Liminal/Cover.lean) turn an average distance guarantee into one center that works for every distant target. [Upper](Liminal/Upper.lean) chooses the release time by maximizing over actual size-$k$ menus.
4. [Sample](Liminal/Sample.lean) chooses each list entry to make the cross term in the squared error nonpositive. This deterministic argument works for both lists of ignitions. [Finish](Liminal/Finish.lean) proves that a planned ignition which has already burned can be skipped without losing coverage.

The resulting [cube_upper](Liminal/Upper.lean) guarantees completion by any positive integer $N$ satisfying

$$
N\ge nF(h)+2m+2n/\sqrt m+1
$$

for any positive integer $m$. For the uniform limit, one first takes $m$ large enough for the desired accuracy and then takes $n$ large relative to $m$.

## Proof of the lower bound

The formal proof uses **independent biased signs** in place of the fixed-weight layers used in the PDF. This changes the error analysis. The two-block interpolation and persistent game rules stay the same.

1. [Schedule](Liminal/Schedule.lean) proves the inequalities for an interpolated path of block means. In particular, delaying the ignition of an old reveal cannot invalidate the separation estimate.
2. [Tail](Liminal/Tail.lean) bounds the probability that any one of finitely many linear tests fails. For a sign vector $X$ of mean $u$ and coefficients $|f_i|\le1$, the product of the factors $1+t f_i(X_i-u_i)$ has expectation one. A lower bound on its logarithm controls positive deviations of the sum. Summing over the tests requires no independence between tests.
3. [Typical](Liminal/Typical.lean) adds one test for the log probability of a vertex. The accepted vertices carry more than half the mass, and each has small mass. This gives a lower bound on their number.
4. [Lower](Liminal/Lower.lean) uses the tests for future means and previous ignitions to find fresh menus. A final application produces a surviving vertex. [Delay](Liminal/Delay.lean) translates those statements into a strategy against every response. The module also proves a separate volume bound for capacities near the whole cube.
5. [Blocks](Liminal/Blocks.lean) and [BlockLower](Liminal/BlockLower.lean) specialize the argument to two blocks. [Robust](Liminal/Robust.lean), [Scalars](Liminal/Scalars.lean) and [AsymptoticLower](Liminal/AsymptoticLower.lean) handle integer rounding, entropy slack and dimension thresholds. All these estimates are discharged before the final theorem.

## Reproduction and scope

See the [build commands](README.md#reproduce-the-lean-proof). The audit checks 26 declarations, including both final theorems. The only reported axioms are propositional extensionality, classical choice and quotient soundness. The Python wrapper rejects missing reports or unexpected dependencies, including the axiom Lean uses for an admitted proof. The mathematical derivations are checked by Lean.

The verified result establishes the leading term in Theorem 3. The sharper error estimates in the PDF, the exact small-capacity theorem, the scalar evaluation and the decimal certificates remain separate claims. A reviewer should compare the formal definitions with the intended rules and check the literature for prior work. The formal proof alone cannot establish priority.
