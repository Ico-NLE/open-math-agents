# A certificate for six-coordinate winning witnesses

Fix a bias $1/4\le p\le1/3$. Suppose every set of weight at least $p$ contains a subset of weight at least $p$ with at most six coordinates. Then the probability of reaching the quota is at least $p$, in every finite dimension.

Sort the weights in decreasing order and divide by $p$, so that the winning quota is one. Pad with zeros if necessary. Write $n=18$, let $x_i$ be the first $n$ scaled weights, and denote by $R$ the sum of all later weights. The heaviest weight either wins alone or gives an initial losing singleton.

For a losing six-element subset $S$ of the prefix, append every coordinate after $\max S$, including the tail. The resulting set still loses. Its six heaviest members are exactly those of $S$, up to ties of equal weight, so any subset of at most six has weight at most the weight of $S$. This is the only step that uses the witness-size hypothesis. A smaller losing subset is used without any extension.

Each split tests a specified subset. On its winning branch every prefix selection with at least the same number of elements in each initial segment also wins. This follows by summing the initial-segment counts against the nonnegative gaps $x_j-x_{j+1}$, taking $x_{n+1}=0$. Let $W$ be the union of these known winning events on the first $n$ independent coordinates. The checker enumerates the full $2^{18}$-point prefix cube.

At each leaf the certificate supplies rational multipliers. A positive multiplier uses a known loss, extended as above when its size is six. A negative multiplier uses a known winner with its original subset. For each $1\le j\le n$, the signed sum of the corresponding initial-segment counts must be at least $j$. The total positive multiplier on extended losses must also be at least one, covering $R$. The inequalities for wins and losses, multiplied with the indicated signs and added, give
$$
 1/p=R+\sum_{j=1}^n j(x_j-x_{j+1})<H,
$$
where $H$ is the sum of all multipliers. The tail coverage guarantees a positive coefficient on a strict loss. If $H\le3$, this leaf is impossible. Otherwise the checker evaluates $W$ at $r=\max(1/4,1/H)$. A leaf that uses only a direct probability bound evaluates $W$ at $1/4$. In either case the cardinality counts give $\Pr_r(W)\ge r$ by exact integer arithmetic. The fixed increasing event comparison theorem `WeightedBernoulli.Threshold.propagate` gives $\Pr_p(W)\ge p$. Every full selection with prefix in $W$ wins.

Run `python3 weighted_bernoulli_prefix_certificate.py` in this directory. The replay checks both children at all 83,186 splits and all 83,187 leaves. Together with the separate unrestricted certificate in dimensions through sixteen and the strip reduction in Lean, this leaves dimension at least seventeen and an inclusion-minimal winning set of size at least seven in the upper strip as necessary conditions in the search for a counterexample.
