# Three arbitrary weights and any number of equal weights

For all $0\le p\le1/3$, the weighted Bernoulli conjecture holds when all but at most three weights are equal. Normalize the ordinary weights to one and write the three exceptional weights as $a\ge b\ge c\ge0$. There are $n$ ordinary coordinates. Zero exceptional weights can be added without changing the probability.

We first work on $1/4<p<1/3$. The two endpoints follow from the reciprocal-bias colouring argument. For $n\le13$ the unrestricted finite certificate in this directory applies in dimension $n+3\le16$.

## Merging the largest pair

Write $q=1-p$. For a fixed pair of distinguished coordinates, let $H,A,B,D$ be the winning probabilities after setting their bits to $00,10,01,11$. If the vector with the pair replaced by a single coordinate of their combined weight obeys the conjecture, then $qH+pD\ge p$. Hence $qH\ge p(1-D)$, and $q^2H\ge p^2(1-D)$ because $q\ge p$. Whenever $A+B\ge1$, the original winning probability is therefore at least $p^2+pq=p$. This algebra is also verified in `WeightedBernoulli.Threshold.split_of_middle_sum`.

Apply this observation to the pair $a,b$. The merged vector has at most two exceptional weights. Conditional on the bit at $c$ being $v$, the cuts on the ordinary binomial variable in the two middle outcomes sum to
$$
 2np-(1-2p)(a+b)+2pc-2vc.
$$
If $a+b-2c\ge6$, this is at most $2np-2$ for both values of $v$. The binomial cut inequality proved for two exceptions gives conditional middle probabilities with sum at least one. Averaging over $v$ proves the desired estimate. [Two-exceptional-weight theorem and binomial cut inequality](weighted_bernoulli_two_exceptions.md)

It remains to take $a=c+x$, $b=c+y$, $0\le y\le x$ and $x+y\le6$. If $c\ge n$, the normalized ordinary mass is at most $1/4<p$. If any exceptional coordinate reaches the quota it suffices by itself. Otherwise the three exceptional coordinates and the ordinary remainder form four groups each lighter than $p$, three of which are singletons. The theorem `WeightedBernoulli.Threshold.three_singleton_classes` in `WeightedBernoulli.lean` proves this case. Thus the finite verification below may restrict $c$ to $[0,n]$.

## At least one hundred ordinary coordinates

Write $Z_n=\operatorname{Bin}(n,p)-np$ and $\sigma^2=npq$. Replacing $Z_n$ by independent centered normal noise of variance $\sigma^2$ changes the winning probability by at most
$$
 \frac{14}{25}\frac{p^2+q^2}{\sqrt{pq}}\frac1{\sqrt n}
 \le \frac{21}{25\sqrt n}.
$$
This follows by conditioning on the three exceptional bits, applying the uniform Berry–Esseen bound at the resulting cut, and using $p^2+q^2\le5/8$ and $pq\ge3/16$. The bound also holds at a strict distribution-function cut by continuity of the normal CDF. [Shevtsova's independent-summand constant](https://www.mathnet.ru/eng/ia252)

Replace each exceptional weight by their common arithmetic mean $m=(a+b+c)/3$ while keeping the Gaussian noise. Conditional on $h$ successful exceptional bits, each $h$-element subset is equally likely. The deviation $D_h$ of its selected weight from $hm$ has mean zero. For $h=0,3$ it vanishes. For $h=1,2$ its variance is
$$
 \frac{x^2+y^2}{3}-\frac{(x+y)^2}{9}\le\frac{2(x+y)^2}{9}\le8 .
$$
The winning probability under normal noise is the average of $\Phi((m(h-3p)+D_h)/\sigma)$. Since $\sup|\Phi''|=1/\sqrt{2\pi e}<1/4$, Taylor's formula and the zero conditional mean bound the loss from the deviations by $8/(8\sigma^2)$ when $h=1,2$. The probability of these two values together is $3pq$. The total loss is at most $3/n$.

For three equal exceptional weights and independent symmetric noise, the winning probability is at least $p+15/128$. To see this when $m>0$, condition on the absolute noise and average its two signs. Write the absolute noise as $tm$. If $t\ge3p$, the positive sign guarantees a win, giving average at least $1/2$. If $0\le t<3p$, one successful exceptional bit suffices with the positive sign and two suffice with the negative sign, because $3p\le1$ and $3p+t\le2$. The average is at least
$$
 \tfrac12\big(\Pr[\operatorname{Bin}(3,p)\ge1]+\Pr[\operatorname{Bin}(3,p)\ge2]\big)
 = (3p-p^3)/2.
$$
Both lower bounds exceed or equal $p+15/128$ throughout the strip. Indeed $1/2-p\ge1/6$, and $(p-p^3)/2$ is increasing there with value $15/128$ at $p=1/4$. For $m=0$ normal symmetry gives probability $1/2$ directly.

Combining these inequalities leaves a strictly positive margin for every $n\ge100$, since
$$
 \frac{15}{128}-\frac{21}{25\sqrt n}-\frac3n
 \ge \frac{15}{128}-\frac{21}{250}-\frac3{100}>0.
$$

## Fourteen through ninety-nine ordinary coordinates

The companion verifier starts with the full box for $p,c,x,y$ in $[1/4,1/3]\times[0,n]\times[0,6]\times[0,3]$. It discards only portions disjoint from $y\le x$ or $x+y\le6$. For an exceptional selection $S$ with $h$ successful bits, the ordinary success count must reach
$$
 np+(3p-h)c+(p-\mathbf 1_{a\in S})x+(p-\mathbf 1_{b\in S})y.
$$
This expression increases with $p$. At the upper bias endpoint, the verifier maximizes its affine expression over the remaining weight intervals, using exact rational endpoints. The ceilings of these eight upper bounds give a single sufficient winning event $W$ throughout the box. Each additional exceptional success weakens the cut at every parameter point, so $W$ is increasing. The verifier computes the binomial tails at the lower bias endpoint $r$. If $\Pr_r(W)\ge r$, the fixed-event comparison theorem `WeightedBernoulli.Threshold.propagate` proves the entire box. Otherwise it bisects an interval and checks both children.

Run `python3 weighted_bernoulli_three_exceptions.py`. Exact arithmetic verifies 21,120 boxes over all 86 values of $n$, with maximum bisection depth thirteen. For the smaller dimensions run `python3 weighted_bernoulli_certificate.py`.

Deleting coordinates and rescaling preserves the class with at most three exceptional weights. The disjoint-sampling argument in the two-exception proof therefore transfers the upper strip to every smaller positive bias. The case $p=0$ is immediate. [Bias transfer](weighted_bernoulli_two_exceptions.md#every-smaller-bias)

The proof uses the cited analytic estimates and the exact Python calculations. A Lean formalization of this three-exception theorem is still open.
