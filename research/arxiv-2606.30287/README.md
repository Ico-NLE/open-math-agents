# Partial results on weighted Bernoulli sums

Let the positive weights sum to one and let each coordinate be chosen independently with probability p. A set wins when its weight is at least p. These files accompany the [Lean reduction](https://github.com/lefttosolve2/open-math-agents/pull/42953) for the [Milojević–Sudakov conjecture](https://arxiv.org/abs/2606.30287).

## Results

* In dimensions one through sixteen the conjectured inequality holds for all real weights and all biases from zero to one third. An exact certificate covers both branches at 253,217 splits and verifies 253,218 leaves.
* In any dimension, for a bias from one quarter to one third, the inequality holds if every winning set contains a winning subset of size at most three. Lean checks the induction from the finite base in `WeightedBernoulli.Threshold.rank_three_from_sixteen`. The base is supplied by the integer-arithmetic certificate.
* It therefore suffices to consider dimension at least seventeen, a bias strictly between one quarter and one third, and an inclusion-minimal winning set of at least four coordinates. The full conjecture remains open.

## Verify the certificate

Run this command from this directory with Python 3.10 or later. The checker uses the standard library.

```sh
python3 weighted_bernoulli_certificate.py
```

The SHA-256 digest of the compressed certificate is `90180afb0e06bbd1fd61abf99f127ba58a023231ee55e7e654deee0598b5c736`. The checker reconstructs winning sets by prefix dominance and checks rational bounds for the losing sets. At each leaf it evaluates a fixed increasing event with integer arithmetic. The theorem `WeightedBernoulli.Threshold.propagate` extends that bound to the entire interval represented by the leaf.

## Verify the structural result

With the repository's configured Lean 4.33.1 environment and the problem statement module built, run the following from the repository root.

```sh
bundle="$PWD/research/arxiv-2606.30287"
(cd .oma/formal-conjectures && lake env lean "$bundle/WeightedBernoulli.lean")
```

The structural argument takes the two smallest weights a, b and the largest weight c. If a+b+c is below the quota, merging a and b preserves the three-coordinate witness condition and can only decrease the winning probability. In the other case the selection of c and any two additional coordinates wins. Given c, the probability of failure is at most the probability of seeing at most one success among sixteen other coordinates. Without c, choose a winning set T of size at most three, choose an index i in T, and find another winning set of size at most three avoiding both c and i. The events of selecting T and of omitting i while selecting the second set are disjoint. Together they provide the compensation required by the induction. The [two-page note in Russian](weighted-bernoulli-triples.pdf) includes the estimates and the finite certificate argument.
