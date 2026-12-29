# The two analytic estimates in the classification

A time derivative is controlled only **in combination** with a sum of
squares. The main observation is that a weak estimate of a time increment
can be tested against a smoother vector at a smaller scale. The error
then contains the same increment at that smaller scale. Absorbing it
gives a power of the scale. This small gain is all that is needed.

[The fixed system](QINilpotent/PaperI/EstimateEnergy/Fixed.lean) and
[the two corollaries for potentials](QINilpotent/PaperI/EstimateEnergy/Potentials.lean)
give a direct proof of the estimates used in
[§11](QINilpotent/PaperI/TraceHeat/Inversion.lean) and
[§14](QINilpotent/PaperI/UpperInversion/Theorem.lean) of Paper I.
[Lemma 3.4 of Paper I](https://github.com/hydeparksa/qi-nilpotent-current/blob/d8ea7edeccad298490a2009330ca567d6ae23d1d/final-paper/rigidity/estimates.tex#L329)
uses the same argument. The manuscript keeps the original rational
weights and uses weighted polynomial moments. Here we clear denominators
and describe cancellation in terms of translated polynomials, as in Lean.
The [external theorem register](EXTERNAL_RESULTS.md) covers the separate
heat kernel argument for more general systems.

## The fixed system

Work in exponential coordinates on a free nilpotent group $F$. Write $D_r$
for a positive grading, $Q$ for the sum of its weights on a homogeneous
basis and $\nu$ for Lebesgue measure up to a constant. Choose $d\ge1$
such that $\|D_R\|\le R^d$ for all sufficiently large $R$. The free
generators consist of spatial letters $X_i$ of weight $a\ge1$, one time
letter $Y$ of weight $2a$, and auxiliary letters $Z_j$ of arbitrary
positive integral weights. Regard them as left invariant fields. Put

$$
 H=Y+\sum_i X_i^2,\qquad
 \mathcal P=\{H\}\cup\{Z_j^2:j\}.
$$

Paper I §11 has no auxiliary letters. In §14 all the auxiliary estimates
are available at order two. Section 5 below explains the random drift.

Write $T_g f(x)=f(xg)$.
For a smooth function $f$ put
$E_U(f)=\|f\|_{L^2(U)}+\sum_{P\in\mathcal P}\|Pf\|_{L^2(U)}$.

Suppose $q>1$, $\alpha>0$, and $W_n$ are real tempered distributions with
the exact scaling of [EstimateRaw/Scale.lean](QINilpotent/PaperI/EstimateRaw/Scale.lean),

$$
 W_n\big(R^{-Q}\phi\circ D_{1/R}\big)=\alpha^j W_{n+j}(\phi),
 \qquad R=q^j.
$$

Assume a common finite Schwartz order with an almost surely finite random
bound at each scale. Suppose every $P W_n$ has the high square estimate
of [EstimateRaw/Basic.lean](QINilpotent/PaperI/EstimateRaw/Basic.lean).
That is, after imposing sufficiently many vanishing moments, tests
supported on any one compact set with bounded derivatives up to a
suitable order have pairings dominated by a common sequence $B_n$.
For every finite set $I$ we require $\sum_{n\in I}|B_n|^2\le U^2$
almost surely, with one random variable $U$ whose $L^p$ norms grow at
most polynomially in $p$. See the [square estimate](QINilpotent/PaperI/ListSquare/Basic.lean).
The order of cancellation is independent of the compact set.
Then **the same estimate holds for** $W_n$. We first prove this for fixed letters.
All distribution estimates below are pointwise on the common set of full
measure supplied by the assumptions.

## 1. A local averaging estimate

Take nested open coordinate balls $U\Subset V$. Choose one smooth compact
kernel $\eta$ of mass one. Write
$\eta_t(x)=t^{-Q}\eta(D_{1/t}x)$ and
$(f*g)(x)=\int f(y)g(y^{-1}x)\,dy$. We claim that for small $0<t\le1$,

$$
 \|f-f*\eta_t\|_{L^2(U)}\le C_{U,V}\sqrt t\,E_V(f).
 \tag{1}
$$

Only smooth $f$ will be used. The constants can depend on the balls and
on the chosen letters.

### Local energy and the auxiliary directions

Choose a smooth cutoff $\chi$ supported in an intermediate ball, equal to
one on a neighbourhood of $\overline U$. Put $h=\chi f$. Then

$$
 L:=\|h\|_2+\|Hh\|_2+\sum_i\|X_i h\|_2+\sum_j\|Z_j h\|_2
 \le C E_V(f).
 \tag{2}
$$

The [local energy identity](QINilpotent/PaperI/EstimateEnergy/Local.lean)
for a second cutoff $\xi$ is

$$
 2\int \xi\sum_i |X_i f|^2
   = \int f^2 H^*\xi - 2\int \xi f Hf .
$$

Indeed, expand $H(f^2)$ and transfer $H$ to $\xi$.
Choose $\xi$ non-negative and equal to one on the support of $\chi$,
still supported inside $V$. This controls the first derivatives needed
to expand $H(\chi f)$. Apply the same identity with a single field $Z_j$
and zero time derivative. Thus [one cutoff suffices](QINilpotent/PaperI/EstimateEnergy/LocalRows.lean)
for all the estimates in (2).

### Why the time direction also gains a power

By [Powers.steps_compact_box](QINilpotent/PaperI/PowerTravel/Compact.lean)
the inverse of the support of $\eta$ lies in products of at most $N$
generator segments with parameters of absolute value at most one.
The same $N$ works after any dilation if segment parameters are multiplied
by the corresponding powers of its radius. For $0<t\le1$ define

$$
 f_Y(t)=\sup_{|s|\le t^{2a}}\|T_{\exp(sY)}h-h\|_2.
$$

Absorb the kernel’s $L^1$ norm into $N$, enlarging it if necessary.
Telescoping the product using unitarity and the fundamental theorem of calculus for the other
letters, gives

$$
 \|h-h*\eta_t\|_2\le N(tL+f_Y(t)).
 \tag{3}
$$

Choose a fixed $0<c\le1$ so small that $2N\sqrt c<1$. For
$|s|\le t^{2a}$ write $T_s=T_{\exp(sY)}$ and $v=h*\eta_{ct}$.
Unitarity on the full group gives

$$
 \|(T_s-1)h\|_2^2
 \le 2|\langle (T_s-1)h,v\rangle|
       +2f_Y(t)N(ct L+f_Y(ct)).
$$

In the first term integrate
$\langle Yh,T_{-\sigma}v\rangle$ from $0$ to $s$. Substitute
$Yh=Hh-\sum_i X_i^2h$ and integrate by parts once in each $X_i$.
Crucially one differentiates the **translated smooth kernel**. The spatial
fields need not commute with the time flow. In fact

$$
 \|X_i T_{-\sigma} v\|_2
 \le \|h\|_2\|X_i T_{-\sigma}\eta_{ct}\|_1
 \le C_c t^{-a}\|h\|_2.
$$

To see the last estimate, dilate by $t$. The kernel at scale one is
$T_{-\sigma/t^{2a}}\eta_c$ with time parameter of absolute value at
most one. This is a smooth family on a fixed compact set. Also
$\|T_{-\sigma}v\|_2\le\|\eta\|_1\|h\|_2$. Hence the first term is at most
$C_c t^{2a}(1+t^{-a})L^2\le C'_c tL^2$. Taking the supremum in $s$
and solving the quadratic inequality yields

$$
 f_Y(t)\le C''_c \sqrt t\,L + 2N f_Y(ct).
$$

The supremum of $f_Y(t)/\sqrt t$ on $(0,1]$ is finite since $h$ is
smooth of compact support and $f_Y(t)\le t^{2a}\|Yh\|_2$. Divide by $\sqrt t$,
take the supremum and move the term with coefficient $2N\sqrt c$ to the left.
This eliminates the uncontrolled $\|Yh\|_2$ and proves
$f_Y(t)\le C\sqrt t\,L$. Combine (2) and (3), taking $t$ small enough
that $\chi=1$ on $U(\operatorname{supp}\eta_t)^{-1}$. This proves (1).

The [normalised increments](QINilpotent/PaperI/EstimateEnergy/Time.lean)
are controlled in an arbitrary orthogonal representation. See the
[translated tests](QINilpotent/PaperI/EstimateEnergy/TimeAverage.lean),
[time estimate](QINilpotent/PaperI/EstimateEnergy/TimeTest.lean) and
[local estimate](QINilpotent/PaperI/EstimateEnergy/LocalAverage.lean).
The last uses the reflected kernel for the right average.

## 2. A seminorm that closes under rescaling

Point evaluation could cost extra derivatives at each iteration. Use a local
$L^2$ norm throughout the iteration and pay for point evaluation only on
a kernel which has already been smoothed, and once at the end.

Let $B_s$ denote the Euclidean coordinate ball of radius $s$ about zero.
Call a compact smooth kernel $K$ centred to order $M$ if

$$
 \int K(z) p(b z^{\pm 1} b')\,dz=0
$$

for every $b,b'\in F$ and ordinary coordinate polynomial $p$ of degree
strictly below $M$. This implies ordinary cancellation to order $M$.
Conversely sufficiently many ordinary moments imply this condition, since
BCH gives a uniform degree bound on the maps in the integrand. This class
is stable under inversion, left and right translations, differentiation
along translations, and graded dilations. For dilation, conjugate the two
translations by the group automorphism and compose $p$ with a linear map.

Choose an integer $b$ at least the fixed order of $W_0$ and at least the
test derivative orders of all the residual estimates on one sufficiently
large compact set containing $\{y^{-1}x:y,x\in\overline B_1\}$.
Choose $M$ at least their cancellation orders. It may be enlarged below
without changing $b$. Combine the finitely many residual majorants into
a single non-negative square majorant $B_n$. Define

$$
 A_n=\sup_K \|K*W_n\|_{L^2(B_1)},\qquad
 (K*W)(x)=W\big(z\mapsto K(xz^{-1})\big),
$$

with the supremum over kernels centred to order $M$, supported in
$\overline B_1$ and bounded by one in $C^b$. This supremum is only
auxiliary and need not be measurable. By the fixed order bound and
[push_growth](QINilpotent/PaperI/EstimateRaw/Order.lean) there is a
deterministic $D\ge1$ independent of $M$ such that
$A_n\le C_\omega D^n$. The factor $\alpha^{-n}$ is included in $D$.
The constant $C_\omega$ need not be integrable.

For any test $\psi$ centred to order $M$ supported in $\overline B_1$,

$$
 |W_n(\psi)|\le C A_n \|\psi\|_{C^{b+m}},\qquad m=\dim F+1.
 \tag{4}
$$

Indeed take $K(z)=\psi(z^{-1})$ and evaluate $K*W_n$ at the identity.
Right invariant derivatives of this function differentiate $K$ on the
left side of the convolution. The corresponding kernels remain centred,
with the same support. Coordinate derivatives up to order $m$ are bounded
in local $L^2$ by the same collection of right invariant derivatives with
smooth bounded coefficients. To control the value at zero, expand
at a variable point $x$ of the ball and average the Taylor formula
evaluated at zero. In the remainder the factor $(1-t)^{m-1}$ exactly
cancels the inverse Jacobian of $x\mapsto (1-t)x$. Cauchy–Schwarz on the
unit ball gives (4). See the [Taylor argument](QINilpotent/PaperI/EstimateEnergy/Evaluation.lean),
[change of frame](QINilpotent/PaperI/EstimateEnergy/Frame.lean) and
[point evaluation](QINilpotent/PaperI/EstimateEnergy/Recover.lean).

## 3. Large-scale cancellation and local iteration

Fix $j>0$, set $R=q^j$, and take a kernel in the definition of $A_n$.
Use its compression $K_R(y)=R^Q K(D_R y)$ and put
$u=K_R*W_{n+j}$. For large $R$ this kernel is supported in $B_1$.
With $D_0=Q+db$, scaling gives

$$
 \|u\|_{L^2(B_1)}\le C R^{D_0}A_{n+j},\qquad
 \sum_{P\in\mathcal P}\|Pu\|_{L^2(B_1)}
 \le C R^{D_0} B_{n+j}.
 \tag{5}
$$

For the [second inequality](QINilpotent/PaperI/EstimateEnergy/Residual.lean) use $Pu=K_R*(PW_{n+j})$ and the ordinary
moment bounds for $z\mapsto K_R(xz^{-1})$. All supports and coordinate
changes here lie in the fixed compact sets used in choosing $b$.

For $x\in B_{1/2}$ the average $(u*\eta_t)(x)$ is $W_{n+j}(\psi_x)$ with

$$
 \psi_x(z)=\int K(y)\eta_t\big(z^{-1}(D_{1/R}y)^{-1}x\big)\,dy.
$$

This follows by changing variables in the convolution and passing the
distribution through the compact integral. The [interchange](QINilpotent/PaperI/EstimateEnergy/Interchange.lean)
uses a finite smooth partition of unity to approximate a continuous
family of Schwartz tests in the finitely many seminorms needed by the
distribution. See also the [change of variables](QINilpotent/PaperI/EstimateEnergy/InterchangeConvolution.lean).
For all sufficiently large $R$ and small $t$, each $\psi_x$ is supported
in $B_1$. It is [centred to order $M$](QINilpotent/PaperI/EstimateEnergy/AveragePair.lean). Indeed in the integral in $z$
substitute $z=(D_{1/R}y)^{-1}xw^{-1}$ and integrate against $\eta_t(w)$.
For fixed $w$ the cancellation in $y$ applies to both signs.

Differentiate up to $b+m$ times in $z$, then use the Taylor expansion of
order $M-1$ in the variable $v=D_{1/R}y$ at zero. Each Taylor term is a
polynomial of degree below $M$ in $y$. On the fixed compact set
$|v|\le C/R$ and every derivative of order $\ell$ of $\eta_t$ costs at
most $C_{\ell} t^{-Q-d\ell}$. Thus (4) gives

$$
 \sup_{x\in B_{1/2}}|(u*\eta_t)(x)|
 \le C R^{-M} t^{-Q-d(M+b+m)} A_{n+j}.
 \tag{6}
$$

Put $\Lambda=2d+1$. Choose $j=\Lambda\ell$, write $r=q^\ell$, and take $t=r^{-2}$,
so $R=r^\Lambda$.
The factor multiplying $A_{n+j}$ in (6) becomes
$C r^{-M+2Q+2d(b+m)}$. For any prescribed positive integer $S$ choose
$M$ sufficiently large that this is at most $Cr^{-S}$. Keep it fixed. See [averaged_decay](QINilpotent/PaperI/EstimateEnergy/TaylorDecay.lean).

Choose $k=S+\Lambda D_0$ nested pairs of balls increasing from $B_{1/4}$ to
$B_{1/2}$, each outer ball being the next inner ball. For their
successive $L^2$ norms $U_i$ of the **same function** $u$, (1), (5)
and (6) give

$$
 U_i\le C\big(r^{-1} U_{i+1}
       +r^{\Lambda D_0} B_{n+j}+r^{-S} A_{n+j}\big).
$$

All constants may depend on $k,M,b$, but are fixed before $\ell$ is chosen.
Iterate this inequality $k$ times and use (5) for $U_k$. This yields

$$
 U_0\le C'\big(r^{\Lambda D_0} B_{n+j}+r^{-S} A_{n+j}\big).
 \tag{7}
$$

In particular no derivative loss accumulates with $k$.
The [finite iteration](QINilpotent/PaperI/EstimateEnergy/Absorb.lean)
in `Energy.nested_decay` permits $k=S+\Lambda D_0$ when $C/r\le1/2$.

## 4. Closing the square estimate

Exact scaling gives
$(K*W_n)(x)=\alpha^j u(D_{1/R}x)$. For large $R$,
$D_{1/R}B_1\subset B_{1/4}$, so taking the supremum in (7) costs at
most $\alpha^j R^{Q/2}$.

To order the choices precisely, first choose $S$ so large that
$q^S>(D\alpha q^{Q/2})^\Lambda$. Then choose $M,k$ as above. Finally
choose $\ell$ large enough that all the support conditions hold and
$\lambda=C'\alpha^j R^{Q/2}r^{-S}$ satisfies $\lambda D^j<1$.
These choices are independent of $n$ and of the sample. With a fixed
finite constant $C_*$ we obtain

$$
 A_n\le \lambda A_{n+j}+C_* B_{n+j}.
$$

Iterate. The remaining term is at most
$C_\omega D^n(\lambda D^j)^h$ after $h$ steps and tends to zero
pointwise. Hence $A_n\le C_*\sum_{h\ge0}\lambda^h B_{n+(h+1)j}$.
This is an admissible square majorant. Indeed each forward shift preserves
the square estimate, and the geometric coefficients are summable. The
[scale selection and absorption lemmas](QINilpotent/PaperI/EstimateEnergy/Absorb.lean)
perform this summation directly on the arithmetic progression. Use
`Energy.large_scale` with $\Lambda=2d+1$ and $G=\alpha q^{Q/2}$.

Apply (4) and take sufficiently many ordinary moments to ensure centring.
Tests on a larger fixed compact set reduce to $B_1$ by a fixed forward
shift using exact scaling. This proves the claimed high square estimate.
See [inner_decay](QINilpotent/PaperI/EstimateEnergy/LocalIteration.lean)
for (7), [localSize_square](QINilpotent/PaperI/EstimateEnergy/Rescale.lean)
for the rescaling, and [rows_of_interior](QINilpotent/PaperI/EstimateEnergy/Interior.lean)
for the passage to the original distribution.

## 5. Random drift

In §14 the time derivative is replaced by a time derivative plus
a linear combination of brackets. Each bracket has the weight of $Y$.
The random coefficients have polynomial bounds on their moment norms.
The triangular change of generators from the manuscript induces a
measure-preserving group automorphism $L_\omega$ linear in exponential
coordinates. Both its norm and the norm of its inverse are bounded by a
quantity $P_\omega\ge1$ with polynomial moment bounds. It commutes with
the graded dilation. See [EstimateDrift/Octave.lean](QINilpotent/PaperI/EstimateDrift/Octave.lean)
and [EstimateDrift/Moments.lean](QINilpotent/PaperI/EstimateDrift/Moments.lean).

For any exactly scaled sequence $V_n$ with high square estimates, consider
$V_n(\phi\circ L_\omega)$ for a test on a fixed compact set. Choose
$j\ge0$ minimal with $R=q^j\ge P_\omega$. Then
$\psi=R^Q\phi\circ L_\omega\circ D_R$ has support in a fixed compact set,
the same ordinary moment conditions and each prescribed finite derivative
seminorm bounded by a fixed power of $P_\omega$ times the corresponding
original bound, up to a constant. Indeed
$\|D_{1/R}\|\le C/R$ in these coordinates. If $\beta$ is the positive
scaling factor of $V$ then

$$
 |V_n(\phi\circ L_\omega)|=\beta^j |V_{n+j}(\psi)|
 \le C P_\omega^N \sum_{i\ge0} 2^{-i} B_{n+i}
$$

for a sufficiently large $N$, absorbing $2^j\beta^j$ by $R<qP_\omega$.
This majorant is admissible by Hölder. No choice of a measurable shift is
needed. The same argument applies to the inverse change of coordinates.
The fixed finite order of $W_0$ is preserved sample by sample.

The direction of substitution follows from
[Drift.pull_op](QINilpotent/PaperI/EstimateDrift/Pull.lean).
Write $L_z$ for the substitution with **positive** parameter $z$ and
$U_z\phi=\phi\circ L_z$. The twisted generators are given by $L_{-z}$.
For the transpose $P^*$ of each row, the cited identity gives
$P^*_{\rm twisted} U_z=U_z P^*_{\rm fixed}$. Consequently

$$
 (P_{\rm fixed}(W_n\circ U_z))(\phi)
 = W_n(P^*_{\rm twisted} U_z\phi)
 = (P_{\rm twisted}W_n)(U_z\phi).
$$

Transfer each twisted row by $U_z$, apply the deterministic argument to
$W_n\circ U_z$, then transfer back by $U_{-z}$. Each row has its own
scaling factor $\alpha/q^{\deg P}$ by homogeneity.

The [transfer theorem](QINilpotent/PaperI/EstimateEnergy/Transfer.lean)
implements this identity on distributions. The [reduction](QINilpotent/PaperI/EstimateEnergy/Reduction.lean)
applies the inverse change to the result. No moment bound on a random heat
kernel enters either estimate.
