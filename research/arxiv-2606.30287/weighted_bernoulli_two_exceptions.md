# Two arbitrary weights and any number of equal weights

For the weights $a,b,1,\ldots,1$, where $a,b\ge0$ and there are $n$ ordinary coordinates, the weighted Bernoulli conjecture holds for all $0\le p\le1/3$. Scaling and permutation preserve the assertion. In particular the two exceptional weights may be distinct and either may be smaller than an ordinary weight.

## Complementary head selections

First take $1/4\le p\le1/3$, put $q=1-p$, and let $B$ be a binomial variable with parameters $n,p$. For real cuts $U,V$,
$$
 U+V\le2np-2 \quad\Longrightarrow\quad
 \Pr[B\ge U]+\Pr[B\ge V]\ge1 .
$$
If either cut is nonpositive its probability is one. Otherwise $k=\lceil U\rceil$ and $j=\lceil V\rceil$ are positive and $k+j\le 2np$. Thus both are interior integers, since $2np\le 2n/3$. Let $D(x\Vert p)=x\log(x/p)+(1-x)\log((1-x)/q)$ and $G(h)=\operatorname{sgn}(h-np)\sqrt{2nD(h/n\Vert p)}$. The binomial CDF bound of Zubkov and Serov gives $\Pr[B<h]\le\Phi(G(h))$ for each interior integer $h$. [Zubkov and Serov, theorem on p. 2](https://arxiv.org/pdf/1207.3838)

We have $G(k)+G(j)\le0$. If both cuts are at most $np$, this follows from the signs. Otherwise the cut above $np$ is closer to the mean than the other cut, or equally far. For $0\le d\le p$ the divergence satisfies $D(p+d\Vert p)\le D(p-d\Vert p)$. Both functions of $d$ vanish with their first derivative at zero. Their second derivatives are ordered because $(p+d)(q-d)\ge(p-d)(q+d)$. Integration gives the comparison, and the divergence increases with displacement on either side. The symmetry of $\Phi$ now gives $\Pr[B<k]+\Pr[B<j]\le1$, proving the cut inequality.

Put $s=a+b$ and $T=p(n+s)$. Given the two exceptional bits, the ordinary success counts must reach one of $T,T-a,T-b,T-s$. The cuts for any complementary pair sum to $2np-(1-2p)s$. If $s\ge6$ this is at most $2np-2$. Write $h_0,h_a,h_b,h_{ab}$ for the corresponding conditional winning probabilities. Then $h_0+h_{ab}\ge1$ and $h_a+h_b\ge1$. The total winning probability satisfies
$$
 q^2h_0+pq(h_a+h_b)+p^2h_{ab}
 \ge p^2(h_0+h_{ab})+pq(h_a+h_b)\ge p.
$$

## Many ordinary coordinates and small exceptional weights

For arbitrary weights put $A_r=\sum_i w_i^r$ and $\rho=A_3/A_2^{3/2}$. The independent-summand Berry–Esseen inequality, applied to $w_i(V_i-p)$ at zero, gives
$$
 \Pr[X>\mathbb E X]\ge \tfrac12-\tfrac{14}{25}\rho\frac{p^2+q^2}{\sqrt{pq}} .
$$
The published general constant $0.5583$ is smaller than $14/25$. [Shevtsova, 2013](https://www.mathnet.ru/eng/ia252)

On the strip, $(1/2-p)\sqrt{pq}/(p^2+q^2)\ge\sqrt2/10>7/50$. Substituting $z=1-2p$ and squaring reduces the first inequality to $(9z^2-1)(2-3z^2)\ge0$ for $1/3\le z\le1/2$. In particular $\rho\le1/4$ suffices for any vector of weights. Here if $a+b\le6$, then $\rho\le(n+216)/n^{3/2}$. This decreases with $n$ and is already below $1/4$ at $n=144$.

## The finite calculation

It remains to check $1\le n\le144$ and $a+b\le6$. The case $n=0$ follows by selecting the larger of the two weights. Order $a\ge b$. Write $k,i,j,\ell$ for the minimum ordinary counts needed when the successful exceptional coordinates are respectively neither, only $a$, only $b$, and both. Clip each count to $[0,n+1]$. If $i=0$, selecting $a$ suffices. If $k\le1$, selecting any particular ordinary coordinate suffices. Hence one may use $k\ge2$, $1\le i\le j\le k$, and $0\le\ell\le i$.

Since $n/4\le T\le(n+6)/3$, the initial threshold $k$ lies between $\lceil n/4\rceil$ and $\min(n+1,\lceil(n+6)/3\rceil)$. Subtracting at most six from the cut changes its clipped ceiling by at most six. When $k\le n$ and $\ell>0$, none of the ceilings were clipped and $|k+\ell-i-j|\le1$. The real cuts on both sides have the same sum, and the rounding error in either sum lies in $[0,2)$. When $k\le n$ and $\ell=0$, the same comparison before clipping gives $i+j\le k+1$.

Each losing selection supplies a strict lower bound on $T$. In particular
$$
 T>k-1,\qquad T>(i+j-2+s)/2,\qquad
 T>\ell-1+s\quad\text{if }\ell>0 .
$$
The middle inequality averages the two bounds from losing selections with precisely one exceptional success. Take the maximum of the applicable lines and divide by $n+s$. Its minimum $r$ over $0\le s\le6$ is attained at an endpoint or an intersection of two lines, because each linear fractional function is monotone or constant between consecutive intersections. Thus the true bias exceeds $r$. The checker discards $r\ge1/3$ and evaluates the four binomial tails at $u=\max(1/4,r)$. It verifies $\Pr_u(W)\ge u$ for the increasing event $W$ with these fixed counts. The theorem `WeightedBernoulli.Threshold.propagate` then gives $\Pr_p(W)\ge p$. Run `python3 weighted_bernoulli_two_exceptions.py` to replay the integer calculations.

## Every smaller bias

Deleting coordinates and renormalizing preserves the family, including remainders with at most two nonzero weights. If its bound holds at bias $u$, put $r=u/(1+u)$. Put each coordinate independently in a reserve with probability $r$. Then sample every unreserved coordinate independently with probability $u$. The reserve and the second sample both have the Bernoulli $r$ product law. If the reserve misses the normalized quota $r$, the unreserved mass exceeds $1-r$. The conditional probability that the second sample reaches $r=u(1-r)$ is therefore at least $u$. If $P$ is the probability of reaching the quota at bias $r$, this gives $P\ge u(1-P)$ and hence $P\ge r$. This is the argument of `lift_remainder` in `WeightedBernoulli.lean`. Iterating from a reciprocal in $(1/4,1/3]$ covers every $0<p\le1/3$ by subtracting an integer from $1/p$ to reach $[3,4)$. The case $p=0$ is immediate.

The finite calculations and the two cited analytic estimates together establish this restricted theorem. The full analytic argument is written here. The Lean reduction in the main PR formalizes a separate, arbitrary-weight estimate for a dominant coordinate.
