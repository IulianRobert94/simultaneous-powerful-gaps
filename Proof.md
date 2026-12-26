# Conditional proof

**Iulian Robert Andrei** · Independent researcher, Bucharest, Romania · [GitHub](https://github.com/IulianRobert94) · [Email](mailto:andreiiulianrobert@gmail.com)

OpenAI Codex assisted as a research, proof and implementation tool. [References J, P and O](PRIORITY.md) give the sources and exact optimization question.

## 1. Statement and external input

Put $U=gA$, $V=gB$ with positive coprime $A,B$ and $g=\gcd(U,V)$. Let $J=|A-B|$, $K=gJ$, $M=\max(A,B)$ and $X=gM$. We consider both signs of $A-B$. Write $R_0=\operatorname{rad}K$, the product of the distinct primes dividing $K$.

We assume the relative independent-orders comparison of [P, §5] with the local arithmetic and frame rules of [J, §§3–5] and [P, §§5.5–5.9]. More precisely we require the following specialization for both profiles below whenever $M/J\ge2^{80}$. This includes the actual markings, flags, weights, shifts and coefficient transfer for the degree-48 fibre. It is the analogue of the hypothesis called $H_{48}$ in the [later source of P](https://github.com/sapinedamo/weak-campana-sums/blob/d50f65215f30efbd4eb956d07caa806623401999/paper/series/III_Gaps.tex#L136-L142), with the profiles and ratio range specified here. The exact powers of two in the earlier conclusions are not assumed as starting thresholds.

For $T=Z^{12}$ take all 48 roots of
$$ f(Z)=(A-B)(T-1)(T-9)^3+64AT^3. $$
Use $F=\mathbb Q(\sqrt3)$, $\zeta=e^{\pi i/6}$ and the marks $P_Z=[\zeta-\zeta^{-1}Z:Z-1]$, with targets $P_\omega$ for $\omega^{12}=1$. Use the metric of [J, §3.1], the positive reflection upper bound and one active real embedding of $F$. The roots are distinct by the branch calculation [J, (11)–(12)] and avoid the real circle $|Z|=1$ since $64A/J>2000$. The flags have height $(\log2)/2$. For the order function $o$ set $dR(t)=dt/t^2$, $R=\int o\,dR$, and $\lambda=R^{-1}\int_{o=2}dR$. The assumed inequality per mark in the notation of [P] is

$$
 \sum_{p,v\mid p} n_v\log p\,(V_v(P_Z)-w_v\log 2)\le R(h(P_Z)+\Phi).
$$

Here $n_v$ are the usual normalized local degrees, $V_v$ is the integral of the pivot readings in that source and $w_v$ the nonnegative weight. We require the local valuation and first-coefficient rules used in [J, §§4–5] and [P, §§5.6–5.8] on this same comparison. The input is external. It includes the stability requirements or the auxiliary comparison used there to remove instability. A verification restricted to $J=1$ would be insufficient.

The two order profiles equal one on $[1,11)$, vanish elsewhere, and equal two on the following subintervals.

| Profile | Set with order two |
|---|---|
| A, from [J] | $[1+\rho,7-\rho)\cup[5+\rho,11-\rho)$ |
| B, from [P] | $[12/5,48/5)$ |

Here $\rho=3-\sqrt{40-72\sqrt{3/11}}$ and $\beta=46/\rho$. For arbitrary reduced endpoints write $m=v_p(A)$, $n=v_p(B)$, $\ell=v_p(J)$. At most one is positive. Define $W_p$ by

$$
 W_p=
 \begin{cases}
 16(3-m)_+ & m>0,\\
 24(2-n)_+ & n>0,\\
 (12-\ell)_++(36-\ell)_+ & \ell>0,\\
 0&\text{otherwise.}
 \end{cases}
$$

The symbol $x_+$ denotes $\max(x,0)$. We discard the optional first-jet savings of [P, §5.9]. Normalize by writing $H=\sum_p W_p\log_2 p/46$, $z=\log_2 M$ and $k=\log_2 J$. In §§2–3 we derive a short list of comparisons of the form

$$ z-k\ge N \quad\Longrightarrow\quad z<b_N+\beta_* H. \tag{1} $$

The verified arithmetic reduction in [Envelope.lean](Envelope.lean) starts at (1).

## 2. Local estimates and the extra two dyadic words

Use the notation $s_d$ from [J, (17)], $s=s_{2/3}$, $w=1/6$ and
$$
 I_1(x;1,d)=\min(x/2,1-x/2),\quad I_2(x;1,d)=\min(x,d,2-x),\quad
 s_d=\frac{12}{R}\left(\int_{1}^{11}I_{o(t)}(t/6;1,d)\,dR(t)-\frac{\log 2}{6}\right).
$$
For $p\ge5$, [J, §5.2] gives the total contribution per prime from the 48 marks, after division by $R$, of at least $sm-\lambda W_p$. The simple and triple centres above zero are important here. At $m=1,2$ their losses sum to at most $12\lambda(1-m/3)+12\lambda(3-m)=16\lambda(3-m)$. The poles have indices 12 and 36.

For the bad primes let $b_p$ bound the remaining deficit after subtracting $\lambda W_p$ and the local valuation of the content $\gcd(A-B,64)$. Profile A has two separated order-two intervals. Its dyadic words in increasing slot order need two additions to [P, §5.6]. With $a=1+\rho$, $b=7-\rho$, $c'=5+\rho$, $d'=11-\rho$, the words for $1\le u<2$ are as follows. A slot $i$ has order $o(2^i u)$.

| Word | Values of $u$ | Reading sequence for contact $c\ge3/8$ | Sequence for $c<3/8$ |
|---|---|---:|---:|
| 1122 | $[1,d'/8)$ | 322103 | 332210 |
| 1121 | $[d'/8,a/2)$ | 32210 | 30221 |
| 1221 | $[a/2,11/8)$ | 322110 | 221130 |
| 122 | $[11/8,b/4)\cup[c'/4,2)$ | 22110 | 22110 |
| 121 | $[b/4,c'/4)$ | 2110 | 1120 |

For B only the words 1122, 1221 and 122 occur. The same reading sequences still work. We use **exact** contact $c$ as in [P, §5.8], essential for the equality of column valuations after a first vanishing. The sequence records the slots requested, with each second occurrence requesting the second layer. In particular a total saving is computed on the successive common kernels.

Here is the finite prescription, with [P, Lemmas 5.6–5.7] as local input. Denote by $P_i(x)$ the recursive propagation operator in Lemma 5.6 with $p=2$, $r=1/2$. For the nonnegative coefficient loss $e\le D$ use each of the eight bins $[a_0,b_0]=[jD/8,(j+1)D/8]$, $0\le j<8$. At each request form depth pairs $(0,0)$, $(c,0)$ or $(c+a_0,a_0)$ according as the number of earlier readings at the slot is zero, one or two. Apply propagation simultaneously to the two arrays and then, at every previously read slot, replace the pair $(x_i,y_i)$ by $(\max(x_i,c+y_i),\max(y_i,x_i-c))$. Perform three rounds of these two updates. Lemma 5.7 then gives the first- or second-layer increment as in the function `saving` of [check.py](check.py). Take the minimum over the eight bins of the sum of all increments, including the slot factor $2^{-i}$.

All entries below are in units of $1/128$. The code verifies the table by rational arithmetic.

| $c$ | $D$ | 1122 | 1121 | 1221 | 122 | 121 |
|---:|---:|---:|---:|---:|---:|---:|
| 3/8 | 1 |88|72|102|80|60|
| 3/8 | 3/2 |88|72|102|80|60|
| 7/16 | 3/2 |88|76|103|80|62|
| 1/2 | 1 |88|80|104|80|64|
| 5/8 | 1/2 |90|78|96|78|64|
| 3/4 | 0 |80|72|76|56|56|
| 7/8 | 0 |80|76|78|60|60|
| 1 | 0 |80|80|80|64|64|
| 5/16 | 2 |84|66|101|80|58|
| 1/4 | 2 |80|64|100|80|56|
| 3/16 | 2 |76|60|99|80|54|
| 1/8 | 2 |72|56|98|80|52|
| 1/16 | 2 |68|47|97|80|50|
| 0 | 3/2 |63|16|96|80|48|
| 0 | 7/6 |49|16|96|80|48|

For each row let $L(c,D)$ equal $\lambda D$ minus the weighted sum of its entries divided by 128, the weight of each word being the $du/u^2$ measure of its set, divided by $R$. In the order of the dyadic cases in [P, Proposition 5.8], the following quantities are upper bounds for the residual deficits. The charges $J_2=6(1/2-1/4)/R$ and $J_3=6(1/3-1/q)/R$, with $q$ the smaller of 6 and the right endpoint of the first double interval, are from [J, Lemma 6].

* For $n\ge2$ use $48L(3/8,1)$. For $n=1$ use $48L(3/8,3/2)-24\lambda$.
* For $1\le m\le6$ use $ms+48L(c_m,D_m)-16\lambda(3-m)_+$ with rows 3 through 8 in order. For $m\ge7$ use $7s-2s_{3/4}+36L(1,0)-J_2$.
* For $1\le\ell\le5$ use $48L((6-\ell)/16,2)-\ell-(48-2\ell)\lambda$. For $\ell\ge6$ use $12L(0,3/2)+36L(0,7/6)-6$, allowing the excess loss as in [P].

At 3, use the lower-contact argument of [P, §5.7] or [J, Lemmas 7–8]. Profile A adds the word 11, for which zero saving suffices. The other words are 122, 121, 12 and 22 in both profiles. The code integrates their savings and applies the ternary cases of [P, §5.8], with the relevant $q$ for each profile. This uses no reverse inequality from an inexact contact.

## 3. The archimedean error at a variable ratio

Fix an integer $N\ge80$ and suppose $M/J\ge2^N$. Put $Y=2^N-1$. Then $|A/(A-B)|\ge Y$ and $\log A\ge\log M-1/Y$. Repeat the unit-circle comparison of [P, §5.5] **at this value of $Y$**. On the circle $|T|=1$, the magnitude of $(T-1)(T-9)^3$ is at most 2000, less than $64Y$. Rouché gives three inner roots and one outer root. For the inner roots $|T|^3\le2000/(64Y)<10^{-18}$. Substituting $|T|<10^{-6}$ gives $|T|^3\le11.4/Y$. For the outer root $|T|^{-1}\le32/Y$ by the reciprocal estimate. The logarithmic Mahler measure is at most $\log(64M)+32/2^N$ by the same circle bound. Each mark contributes $\tfrac12\log(1+\min(|T|,|T|^{-1})^{1/6})$ to the archimedean correction after summation over the fibre. Hence the total error, including $s/Y$, is at most

$$
 E_N=18\log(1+(11.4/Y)^{1/18})+6(32/Y)^{1/6}+32/2^N+s/Y .
$$

This is why the cutoff can be used at several ratios without carrying the unit error everywhere. By the assumed comparison, the local estimates of §2 and the content cancellation of [J, §7],

$$
 (s-1)\log M\le (6+b_2)\log2+b_3\log3+48\Phi+E_N + 46\lambda H\log2.
$$

Here $\Phi$ uses the scalar and reflection integrals in [J, (7)–(8) and Appendix A] for each profile. The following outward bounds follow from [check.py](check.py). The upper bound on $\Phi$ uses the conservative lower estimate $\gamma+\log(2\pi)>2.415$.

| Profile | $s$ lower | $\Phi$ upper | $b_2$ upper | $b_3$ upper | $46\lambda/(s-1)$ |
|---|---:|---:|---:|---:|---:|
| A | 1.3398756 | 0.154980 | −1.7267 | 7.80731 | $\beta$ |
| B | 1.3663667 | 0.145658 | −1.1255 | 8.46645 | $<32.12$ |

The exact identity $s-1=\rho\lambda$ for A is [J, Proposition 9]. Its algebraic relation is $11(16-(3-\rho)^2)(64-(3-\rho)^2)=9216$, with the unique root in $(1,3)$. For example, the code encloses $\rho$ by evaluating this increasing polynomial at rational endpoints. Logarithms are bounded by scaling to $[1,2]$ and truncating the odd series for twice the inverse hyperbolic tangent with a geometric tail, while the fractional powers in $E_N$ are checked by integer powers. All calculations have rational bounds.

For (1), divide by $(s-1)\log2$ and take $\beta_*=\beta$ or $32.12$. The rational checks give the following strict bounds. The table entries use the full intervals, before rounding to the previous display.

| Profile | $N$ | $b_N$ |
|---|---|---|
| A | 80, 141, 252 | 84.65, 81, 80.6 |
| B | 81, 84, 87, 94, 102, 109, 115, 133, 137 | 81, 80.70, 80.35, 79.85, 79.20, 78.75, 78.46, 77.98, 77.95 |

The analytic and numerical part ends here. These twelve inequalities are the exact premises of `Comparisons` in Lean.

## 4. Simultaneous constant and exponent

Assume now that $U$ is cube-full and $V$ is powerful. Positive costs can occur only for $p\mid K$, since away from $K$ neither endpoint loses a prime in the reduction. Put $r=\log_2 R_0$, so $0\le H\le r$. When $K=1$, $H=0$ and comparison B at 81 gives $X<2^{81}$.

Let $K\ge2$, hence $r\ge1$. Suppose
$$ z\ge80.6+\max(k,\beta r). $$
If some prime of $K$ has $W_p\le40$, then $46(r-H)\ge6$. Comparison A at 80 gives
$$ z<84.65+\beta H\le84.65+\beta r-6\beta/46<80.6+\beta r, $$
a contradiction. Otherwise each prime of $J$ occurs to order at most three, giving $k\le3r$. In particular $z-k\ge80.6+28.7r$ because $\beta>31.7$.

* For $1\le r\le2$, comparison B at 109 gives $z<78.75+32.12 H\le78.75+0.42\cdot2+\beta r$.
* For $2\le r\le6$, comparison B at 137 gives $z<77.95+32.12 H\le77.95+0.42\cdot6+\beta r$.
* For $r\ge6$, comparison A at 252 gives $z<80.6+\beta H\le80.6+\beta r$.

All cases contradict the assumption. Multiplication by $g$ gives the asserted radical estimate. Since $g$ is powerful and divides $K$, each $p\mid g$ has $v_p(K)\ge2$ and $v_p(g)+\beta\le\beta v_p(K)$. This proves $gR_0^\beta\le K^\beta$.

## 5. Prime-by-prime weights

For any positive coprime $A,B$ with $J=|A-B|>0$ and all $v_p(J)\le12$ we obtain the additional conditional bound

$$ M < 2^{81+\beta H}=2^{81}\prod_p p^{W_p/\rho}. $$

Indeed each prime of $J$ has $W_p=48-2\ell\ge2\ell$, giving $k\le23H$. Every positive cost is at least 16, so either $H=0$ or $H\ge16/46$. Suppose $z\ge81+\beta H$. Then $z-k\ge81+8.7 H$. For $H=0$ use B at 81. Otherwise each entry in the next table is covered by (1). For the six bounded intervals the right endpoint $u$ satisfies $b_N+0.42u<81$.

| Range of $H$ | Profile and $N$ |
|---|---|
| $[16/46,0.7]$ | B 84 |
| $[0.7,1.5]$ | B 87 |
| $[1.5,2.5]$ | B 94 |
| $[2.5,4]$ | B 102 |
| $[4,6]$ | B 115 |
| $[6,7]$ | B 133 |
| $[7,\infty)$ | A 141 |

In every case $z<81+\beta H$, the desired contradiction. No assertion about a solution of the unit-gap equation follows from this optimization alone.
