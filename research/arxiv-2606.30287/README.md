# Partial results on weighted Bernoulli sums

Let positive weights sum to one and select each coordinate independently with probability $p$. The conjecture is that the probability of selecting weight at least $p$ is at least $p$, for $0\le p\le1/3$. The general case remains open. [Original paper](https://arxiv.org/abs/2606.30287) · [Lean reduction and official checks](https://github.com/lefttosolve2/open-math-agents/pull/42953)

| Result | Verification |
|---|---|
| All weights in dimensions at most sixteen, throughout $0\le p\le1/3$ | Integer certificate with 253,218 leaves |
| All dimensions if every winning set has a winning subset of at most six coordinates, on $1/4\le p\le1/3$ | [Certificate proof on the first eighteen coordinates](weighted_bernoulli_prefix.md), with 83,187 leaves |
| All dimensions and biases $0\le p\le1/3$ if all but at most three weights are equal | [Proof](weighted_bernoulli_three_exceptions.md) using Gaussian approximation and 21,120 rational boxes |
| All dimensions and biases $0\le p\le1/3$ if all but at most two weights are equal | [Proof](weighted_bernoulli_two_exceptions.md) using two published probability bounds and 46,451 exact finite cases |
| All weights with $\sum_i w_i^3/(\sum_i w_i^2)^{3/2}\le1/4$, on $1/4\le p\le1/3$ | [Berry–Esseen estimate and constants](weighted_bernoulli_two_exceptions.md#many-ordinary-coordinates-and-small-exceptional-weights) |
| Strict exceedance at every positive $p\le1/3$ if some $a=w_i$ satisfies $(1-p)\sum_{j\ne i}w_j^2\le(1-2p)^3a^2$ | Lean theorem `WeightedBernoulli.Tilt.strict_of_coordinate` |
| Both remaining hypotheses in the official reduction can require the reverse strict quadratic inequality at every coordinate | Kernel-checked official reduction |

## Replay

The Python verifiers use only the standard library and evaluate all inequalities with integers or rational numbers.

```sh
python3 weighted_bernoulli_certificate.py
python3 weighted_bernoulli_prefix_certificate.py
python3 weighted_bernoulli_two_exceptions.py
python3 weighted_bernoulli_three_exceptions.py
```

The compressed full-dimensional certificate has SHA-256 digest `90180afb0e06bbd1fd61abf99f127ba58a023231ee55e7e654deee0598b5c736`. The compressed six-coordinate witness certificate has digest `de72bdd983e36d8db91a2bd654aa49661f5412b44cba6d4d9021d6bc976723f9`.

With the repository's configured Lean 4.33.1 environment and statement module built, run the following from the repository root.

```sh
bundle="$PWD/research/arxiv-2606.30287"
(cd .oma/formal-conjectures && lake env lean "$bundle/WeightedBernoulliTilt.lean")
(cd .oma/formal-conjectures && lake env lean "$bundle/WeightedBernoulli.lean")
```

## The dominant-coordinate argument

Write $q=1-p$, let $Y$ be the centered contribution of the other independent coordinates, and set $M(t)=\mathbb E e^{tY}$. When $a>p$, selecting that coordinate already gives strict exceedance. Otherwise tilt the remaining variables exponentially until the tilted mean of $Y$ is $a/2$. This parameter exists because the tilted mean is continuous, starts at zero, and tends to $q(1-a)>a/2$.

The tilted variance is at most one quarter of the sum of squared remaining weights. Chebyshev's inequality and the displayed quadratic condition give tilted mass at least $p/q$ to the open interval $(pa,qa)$. For $t\ge0$, each centered Bernoulli factor has $M_i(t)\ge M_i(-t)$, by differentiating the difference of its two hyperbolic sine terms. The product has the same inequality. Undoing the tilt on the interval and applying exponential Markov to the opposite tail give
$$
 q\Pr[Y>pa]\ge p\Pr[Y\le-qa].
$$
Condition on the distinguished bit to obtain $\Pr[X>p]\ge p$. In particular, the single condition $a^2\ge18\sum_{j\ne i}w_j^2$ works across the full range of positive biases.

The larger Lean file also proves `WeightedBernoulli.Threshold.split_of_pair_moment`. In a counterexample of minimum dimension at a fixed positive bias, every pair $a,b$ must satisfy $(p^2+(1-p)^2)ab<p(1-p)\sum_i w_i^2$. The proof compares the vector with its two coordinates merged and applies a second-moment bound to the outcomes with exactly one of the pair selected. The earlier [two-page note in Russian](weighted-bernoulli-triples.pdf) explains the three-coordinate witness result.
