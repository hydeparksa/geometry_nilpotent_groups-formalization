# Repairs for the manuscripts

The principal statements keep their original hypotheses. Two qualifications
matter when reading auxiliary results of Paper II in isolation. Both are
satisfied in the applications.

* In [split:root](#split-root) require dominant integral highest weight.
  The simplest edit is to specify a finite-dimensional generating module.
* In [split:sign](#split-sign) require positive homological degree.
  This excludes the unit in degree zero.

The notes follow the order of the drafts. They include proposed insertions,
proof details and alternative arguments used in Lean. In particular, a
shorter proof below need not indicate a problem with the original argument.
The [Paper I audit](AUDIT-PAPER-I.md) and [Paper II audit](AUDIT-PAPER-II.md)
give the scope of each checked statement. The [revision guide](TEX-EDITS.md) records which proposals were incorporated.

**Further change after the manuscript revision.** Paper I §§11 and 14 now use
the [direct estimate](HEAT-ESTIMATE.md) in Lean. In the first application all
generators are spatial or temporal. In the second, the auxiliary derivatives
are squares and the bracket drift is removed by a change of generators.
A future revision can use this proof in place of the two appeals to the
general time-letter corollary. Keep the citation to Fischer and Ruzhansky if
retaining the full generality of the inversion lemma or that corollary.
The classification itself needs neither conditional result.

## Guide to the notes

The [TeX revision guide](TEX-EDITS.md) gives the two minimal edits and an
index of these notes with links to the corresponding lines of the drafts.
The proposed text for the [two changes of hypothesis](revisions/statements.patch)
and the clarifications in [Paper I](revisions/paper-i.patch) and
[Paper II](revisions/paper-ii.patch) is kept separately for review.
The [marked reading copies](TEX-EDITS.md#reading-copies) show these passages in context.

[Both introductions](#intro-notes) use the same exponential coordinates.

| Paper | Sections | Subject |
| --- | --- | --- |
| I | [§§1–4](#paper-i-start) | Classification, hulls, cuts, analytic estimates and returns |
| I | [§§5–9](#paper-i-geometry) | Least ideal, flag, geometric detection, cones and powers |
| I | [§§10–17](#paper-i-lift) | Scalar tensor, class bound, critical area and the lift |
| I | [§§18–21](#paper-i-choices) | Moving origins, examples, sharp threshold and choices |
| II | [§§1–3](#paper-ii-start) | Examples, finite type, normality and divergence |
| II | [§§4–9](#paper-ii-energy) | Energy tests, faces, adapted metric and flux |
| II | [§§10–12](#paper-ii-walls) | Multiplicities, walls and rotation algebras |
| II | [§§13–15](#paper-ii-diagrams) | Enlarged diagram, highest lines and volumes |
| II | [§§16–19](#paper-ii-leaves) | Projected leaves, commuting pairs and proper faces |
| II | [§§20–24](#paper-ii-relations) | Relations, matrix images and the last rank-one cases |

<a id="intro-notes"></a>

## Both introductions, the use of exponential coordinates

This concerns the foundations of the formalisation. The usual one-sentence invocation of exponential coordinates in the papers can remain. No structure theorem for Lie groups is needed as an external hypothesis. Here is a self-contained alternative for the record.

Write \(A_g=\operatorname{Ad}(g^{-1})\) in coordinates at the identity, and let \(\omega\) be the left logarithmic differential in those coordinates. There is a common \(n\) with \((A_g-1)^n=0\). Under group nilpotence differentiate an iterated commutator with \(g\) fixed. Under Lie algebra nilpotence the action on each lower central quotient has zero differential, hence is constant by connectedness. See [the commutator proof](QINilpotent/Common/ManifoldOrigin/Nilpotent.lean) and [the flag proof](QINilpotent/Common/ManifoldNilpotent/Theorem.lean).

Choose a polynomial \(P\), with \(P(0)=1\), satisfying
\[
 P(X(X+2))(X+2)=2P(X)\pmod {X^{n+1}}.
\]
At step \(k>0\) the new coefficient enters with multiplier \(2^{k+1}-2\). For the square map \(s\) the [corrected coframe](QINilpotent/Common/ManifoldFrame/Data.lean) \(K_g=P(A_g-1)\omega_g\) therefore satisfies \(s^*K=2K\). The derivative of the local inverse of \(s\) has norm at most \(2/3\) sufficiently near the identity. On a small ball the alternating part of the derivative of \(K\) consequently has norm at most \(2(2/3)^2\) times its supremum on that ball. It vanishes. A local primitive based at the identity has derivative one there and doubles under squaring. See [the polynomial recursion](QINilpotent/Common/SquareLog/Recursion.lean), [closedness](QINilpotent/Common/LocalScale/Closed.lean) and [the primitive](QINilpotent/Common/LocalScale/Theorem.lean).

If \(f\) is the local inverse of this primitive, set \(F(x)=f(2^{-k}x)^{2^k}\) for large \(k\). The expression stabilises locally. Two germs commuting with doubling and squaring and having the same invertible derivative coincide, since their transition commutes with doubling and agrees with its differential. Comparing \(F(mx)\) with \(F(x)^m\) and then taking rational multiples gives the [one-parameter law](QINilpotent/Common/LocalOneParameter/Theorem.lean). By doubling, \(F^*K\) is constant along each dyadic orbit and hence is the identity by continuity at zero. Thus \(F\) is a local diffeomorphism everywhere.

It remains to exclude multiple sheets. Along a smooth path \(\gamma\), integrate \(K_{\gamma(t)}\gamma'(t)\) from any chosen preimage of \(\gamma(0)\). This lifts the path, since the times at which it does so form a closed set, open by comparison with a local inverse. Applied to \(F(x)F(ty)\) this gives a continuous \(R(x,y)\) with \(R(x,0)=x\) and \(F(R(x,y))=F(x)F(y)\). Uniqueness of lifts gives the cancellation identities for these translations, hence a covering. Simple connectedness gives bijectivity. See [continuation](QINilpotent/Common/ManifoldLift/Continue.lean), [translation](QINilpotent/Common/ManifoldLift/Translation.lean), [the covering](QINilpotent/Common/LocalCover/Cover.lean) and [the conclusion](QINilpotent/Common/ManifoldLift/Theorem.lean). The [bracket comparison](QINilpotent/Common/ManifoldBracket/Comparison.lean) uses naturality of the bracket of left-invariant vector fields.

<a id="paper-i-start"></a>

<a id="i-rebasing"></a>

## Paper I §§1–2, the group and the hull

[The construction of a distance](QINilpotent/PaperI/AuditHypotheses/Distance.lean)
starts with the given smooth Lie group. The charts give the separation
axiom \(T_1\), which implies Hausdorffness for a topological group. Pull a
Euclidean scalar product back to the tangent space at the identity and
translate it on the left. Comparing two such norms at the identity and
integrating along curves compares the distances on the entire group.
[The resulting equivalence](QINilpotent/PaperI/AuditHypotheses/Comparison.lean)
allows a separate coarse density radius. This is background to
main:classification. It needs no new hypothesis in the text.

For th:main, it suffices to assume a uniform bound on the differential
at the identity. Indeed differentiating the cocycle identity in the
second variable at the identity identifies the differential at \(g\),
in left frames, with the differential at the identity of the rebased
sample. See [the data used in the implication](QINilpotent/PaperI/TangentHull/Data.lean).
[The existence theorem](QINilpotent/PaperI/TangentHull/Existence.lean)
still gives uniform bounds of every order.

In [the definition of a regular hull](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/hull.tex#L37)
it would help to specify two conventions, also understood in
[the introduction](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/introduction.tex#L103).

> The common constants include a radius of coarse density. Rebasing is
> an identity of maps for every sample and every group element.

These conventions hold on the entire compact space of based maps constructed
in §2, before choosing an invariant probability. A bound on the differential
at the identity can thus be applied after rebasing at any point.

<a id="i-hull-net"></a>

## Paper I §2, smooth by successive interpolation on a net

Here is a version that also works for a map \(F\) without any
measurability assumption. Order a separated net, and choose a smooth
compactly supported function \(\chi\) which equals one on a neighbourhood
whose translates by the net cover the source. At \(x\), for each relevant
site \(y\) in order, replace \(h\) by
\[
 h\exp\!\big(\chi(y^{-1}x)\log(h^{-1}F(y))\big).
\]
There are only finitely many steps locally. One weight equals one, so
the result is independent of the starting value. On a small ball about
\(x_0\) use the same list throughout, retaining any zero weights. Packing
bounds the length of the list. After translating at \(x_0,F(x_0)\), all
the parameters lie in a fixed compact set by the coarse upper inequality.
The formula is smooth in these parameters and the local variable. This
gives both bounded displacement and the uniform derivative bounds.

See [interpolation](QINilpotent/PaperI/HullNet/Interpolation.lean),
[the formula in charts](QINilpotent/PaperI/HullPatch/Products.lean) and
[the local lists](QINilpotent/PaperI/HullPatch/Realise.lean).
The choice between this and the centre of mass has no bearing on the
[criterion for a prescribed law](#i-smoothing).

<a id="i-hull-topology"></a>

## Paper I §§2, 18, the topology of the compact hull

The draft takes the closure for [smooth convergence on compact sets](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/hull.tex#L68).
For interpolation on a net, take the pointwise closure first. It is
compact since each evaluation has relatively compact range. The
[local formulae persist in the closure](QINilpotent/PaperI/HullPatch/Stability.lean).
Here is why this gives the same topology on the resulting family.

> At a point \(x\) each map admits a local formula with a parameter in
> a fixed compact space. The parameters need not be unique. For a varying
> pair \((f,x)\) the set of admissible parameters has closed graph, since
> [evaluation is jointly continuous](QINilpotent/PaperI/HullClosure/Topology.lean#L27).
> The formula gives each derivative in exponential coordinates as a
> continuous function on this graph. All parameters over the same pair give
> the same germ. Projection from the graph is a closed surjection, so the
> derivative depends continuously on \((f,x)\). On compact sets of \(x\)
> this gives uniform convergence for each derivative. Order zero gives
> the converse.

See [the projection argument](QINilpotent/PaperI/HullClosure/Jets.lean#L107)
and [the equivalence for arbitrary filters](QINilpotent/PaperI/HullClosure/Jets.lean#L156).
The [existence theorem](QINilpotent/PaperI/TangentHull/Existence.lean#L34)
includes this equivalence on the range of its samples. The same proof
applies to the [family of smoothings](QINilpotent/PaperI/MovingCone/Smoothed.lean)
in [§18](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/moving.tex#L129). The marked theorem
itself only uses the prescribed ergodic data.

<a id="i-hull-law"></a>

## Paper I §2, obtain an ergodic law on the hull

By compactness choose a maximal subgroup stabilising some probability.
Indeed, for a chain of such subgroups the corresponding closed sets of
probabilities are nested. A proper subgroup has a strictly larger normaliser
by nilpotence. Cesàro averaging over one additional normalising element
and taking a limit would then contradict maximality.

A minimal non-empty closed face of the set of invariant probabilities is
a singleton. Maximising the integral of each continuous function cuts out
a subface, and such integrals separate probabilities. The resulting extreme
law is ergodic by restriction to invariant events.

See [existence](QINilpotent/PaperI/HullMeasure/Invariant.lean),
[the face](QINilpotent/PaperI/HullMeasure/Face.lean) and
[ergodicity](QINilpotent/PaperI/HullMeasure/Ergodic.lean).
In §18 the law is prescribed and must itself be decomposed.

<a id="i-free-model"></a>

## Paper I §§2, 7, construct the free model in maximal dimension

Fix a finite-dimensional generating space and a class bound \(c\).
Among nilpotent Lie algebras generated by an image of this space and
of class at most \(c\), take one of maximal dimension. Bracket words
of length at most \(c\) in a basis bound the dimension. In its product
with any other algebra of class at most \(c\) bearing a marking of the
same space, form the subalgebra generated by the paired markings. Its
first projection is onto, and maximality makes this projection an
isomorphism. The subalgebra is therefore the graph of the required
homomorphism. Generation gives uniqueness.

See [the bound](QINilpotent/PaperI/FreeModel/Rank.lean),
[the maximum](QINilpotent/PaperI/FreeModel/Maximum.lean),
[the graph](QINilpotent/PaperI/FreeModel/Graph.lean) and
[the extension](QINilpotent/PaperI/FreeModel/Lift.lean).
The existing use of a free group can be retained without this construction.

<a id="i-moving-uniform"></a>

## Paper I §§2, 18, pass from pointwise to local uniform convergence

Under the common coarse upper bound it suffices to check pointwise
convergence in scaled coordinates to the stated continuous limit.
Two sequences of inputs with the same scaled limit have relative
displacement \(o(R_n)\) by convergence of the rescaled products and
the ball comparison. Their images have the same property. Compare a
varying input with the constant input in scaled coordinates. Compactness
now gives uniform convergence on compact sets by contradiction.
Equivalently one can approximate each input by elements of a growing
finite subset of a dense sequence, retaining simultaneous error bounds
on that finite subset when choosing the scales.

See [varying inputs](QINilpotent/PaperI/GradedComparison/Vary.lean),
[the limiting map](QINilpotent/PaperI/MovingCone/Limit.lean) and
[the diagonal choice](QINilpotent/PaperI/MovingZoom/Dense.lean).

<a id="i-construct-the-common-cuts-directly"></a>

## Paper I §2, common cuts

An alternative to the frequency cut in the proof of le:cuts avoids
unbounded inverses and graph approximation altogether. It proves the
existence assertion for common cuts. The subsequent statements which
specify the *standard* frequency cuts still refer to the ones in the
manuscript.

* At each step take the remaining space fixed by the previous term of
  the upper central series. On this space a chosen element \(z\) of
  the next term acts centrally. Remove the non-negative part of
  \(2(1-\delta)I-S_z-S_z^{-1}\). The difference \(S_z-I\) is invertible
  there by coercivity. A real symmetric contraction \(A\) admits the
  required splitting by iteration. Start at \(B_0=0\) and put
  \(B_{n+1}=(I-A^2+B_n^2)/2\). Differences are bounded in norm by the
  corresponding differences of the scalar iteration for \(A=0\), which
  increases to one. Then \(I-\lim B_n\) is positive and squares to
  \(A^2\). Use the kernel of its difference from \(A\).
* Enumerate a dense sequence in each term with every tolerance
  \(1/(m+1)\). A vector surviving all these tests is invariant, by
  induction up the central series. This also treats non-separable
  Hilbert spaces.
* For an ordinary group cocycle solve the primitive equation on the
  removed summand at \(z\) and subtract that coboundary. The residual
  cocycle vanishes at \(z\). If it vanishes at \([g,z]\), the equation
  \(gz=[g,z]zg\) forces it to vanish at \(g\). This proves the assertion
  by central induction. The integrated version in Lean also establishes
  this argument for unipotent twists by a finite Sylvester equation.
* For a weakly closed one-form, test against smooth vectors. In
  exponential coordinates the resulting scalar form is smooth and
  closed. Poincaré's lemma identifies its integrals along every left
  segment as potential differences. Smooth vectors separate points,
  hence the original Hilbert-valued line integral is a group cocycle.
  Differentiate its primitive on each cut. The passage to arbitrary
  nilpotent Lie algebra twists then follows the second argument of the
  manuscript, using a flag of rows and integration by parts.

<a id="i-standard-band"></a>

## Paper I §§2, 20 and 21, the standard angular cuts

The preceding alternative suffices for existence of common cuts.
For the *standard* cuts the following observation also explains the
specific constant in the rate estimate.

> On a flag summand put
> \[
>       M_r=(2r)^{-1}\int_{-r}^r S_{\exp(tX)}\,dt,\qquad r>0 .
> \]
> The cut is the non-negative spectral subspace of
> \(\sin(1)I-M_r\), including the kernel. Indeed its multiplier is
> \(\sin(1)-\operatorname{sinc}(r\xi)\), with
> \(\operatorname{sinc}(t)=\sin(t)/t\) and value \(1\) at zero.
> This is non-negative precisely when \(|\xi|\ge1/r\).
> Thus the same bounded average defines the cut in §2 and controls
> the size of the primitive in §20.

For a proof avoiding the spectral theorem for unbounded operators,
first take the [closed subspace](QINilpotent/PaperI/ThresholdFlag/Band.lean)
for the bounded self-adjoint operator just displayed. The gap for \(I-M_r\)
on this subspace gives a coarse inverse estimate for \(D_X\).
Closedness and density give [existence of the inverse](QINilpotent/PaperI/AuditAngular/Gap.lean)
on any non-zero reducing subspace of this band. There put
\(p=\|D_X^{-1}\|\). Choose unit \(z_n\) with
\(\|D_X^{-1}z_n\|\to p\) and put \(w_n=D_X^{-2}z_n\).
Skew symmetry gives
\[
  \|w_n+p^2z_n\|^2
  \le p^4-p^2\|D_X^{-1}z_n\|^2\longrightarrow0 .
\]
Thus \(D_X^2w_n+p^{-2}w_n\to0\). Integrate this approximate harmonic
equation along the flow. The odd term cancels under averaging, giving
\(\langle w_n,M_s w_n\rangle/\|w_n\|^2\to\operatorname{sinc}(s/p)\).
The high band at \(r\) therefore gives \(p\le r\). Its intersection
with the low band at \(s>r\), if non-zero, would give \(p\ge s\).
The projections commute, so this also proves nesting.

See [the extremal sequence](QINilpotent/PaperI/AuditAngular/Extremal.lean),
[the two bounds](QINilpotent/PaperI/AuditAngular/Bands.lean) and
[the sharp inverse and monotonicity](QINilpotent/PaperI/AuditAngular/Theorem.lean).
The convention at the edge fixes which band contains an eigenvalue at the
threshold.

<a id="i-deduce-the-conditional-means-from-the-cuts"></a>

## Paper I §2, conditional means on the inner subgroup

One can deduce the vanishing just before eq:grinner from le:cuts, whose
proof is independent of the graded comparison. More generally, fix a row
\(f\) and a direction \(X\) with \(f\rho_X=0\). Then
\(D_X(f p^{(j)})=P_j(f\eta_X)\). The left hand side is orthogonal to
every fixed vector of this flow by skew symmetry. The right hand side
converges strongly to \(f\eta_X\) by centring. For \(X\in\mathfrak d\)
this applies to every row, and every \(D\)-fixed vector is fixed by the
flow. It also proves the conditional mean assertion for ordinary rows
following eq:reversed. See [MC.off_row and MC.conditional](QINilpotent/PaperI/InnerIdeal/Invariants.lean).

<a id="i-sublinearity-from-the-same-cuts"></a>

## Paper I §2, eq:little from the common cuts

An alternative to the first paragraph of le:scaling is to apply the
integrated form of le:cuts on the group under consideration. It holds
for a strongly continuous orthogonal representation with any invariant
subspace of fixed vectors. Each centred additive cocycle \(f\) satisfies
\(P_j f(g)=S_g p_j-p_j\), using a scalar coefficient. On a given compact
generating set \(B\), the image \(f(B)\) is compact in \(L^2\).
Consequently strong convergence and contractivity give
\(\sup_{g\in B}\|(1-P_j)f(g)\|_2<\varepsilon\) for large \(j\). Fix
one such cut. The cocycle law gives
\[
  \sup_{g\in B^n}\|f(g)\|_2\le 2\|p_j\|_2+n\varepsilon .
\]
This proves eq:little in \(L^2\) at once. The integral of the stationary
velocity on a unit interval lies in the same moment ball as its
integrand, by closedness and convexity in \(L^2\). This gives the raw
linear bound on every finite moment. For a positive integer \(k\) use
\[
  \|f(g)\|_{k+1}^{k+1}\le\|f(g)\|_2\|f(g)\|_{2k}^k.
\]
Orthogonality to the fixed vectors of each flow follows by pairing
the cut identity with such a vector, taking the limit and differentiating
at zero. The same proof applies to the inner subgroup in its own chart.
See [Additive.little](QINilpotent/PaperI/ScaleSmall/Little.lean),
[eq_little](QINilpotent/PaperI/ScaleSmall/LittleAll.lean) and
[inner_little](QINilpotent/PaperI/ScaleSmall/Inner.lean).

<a id="i-scaled-word-charts"></a>

## Paper I §2, le:scaling, scaled coordinates

The formal proof uses a word chart in place of the free presentation.
Here is the reason it can be used uniformly in the inverse scale \(t\).
Split the actual lower central series and write \(\delta_t\) for the
resulting linear dilations. For \(t\ne0\) transport the logarithmic
group law by \(\delta_t\). The rescaled brackets are polynomial in \(t\)
since a bracket of weights \(i,j\) has weight at least \(i+j\).
The finite inverse logarithmic differential therefore has polynomial
coefficients as well. In the logarithmic equation for one segment, a
change in the current position in \(\gamma_i\) changes the derivative
by an element of \(\gamma_{i+1}\). Picard iteration gives the entire
product after finitely many steps. Specialising the derivative of
conjugation at \(t=0\) identifies the graded bracket.

In the graded group the conjugates of horizontal vectors by horizontal
words span the algebra. Indeed their span is invariant under the
adjoints of all horizontal exponentials, hence under bracketing by the
first layer. Choose a basis among these conjugates. For each basis
vector take the corresponding conjugate of a variable horizontal
segment. Use the same words at every \(t\), with the transported
product. They are all centred for every \(t\). Multiply them with the
basis coordinates as parameters. The derivative in those parameters
at \((0,0)\) is the identity. Keeping \(t\) as an extra coordinate,
the inverse function theorem gives a continuous word section on a
neighbourhood of \((0,0)\). For a neighbourhood of \((0,x)\) take
a fixed small root and repeat its word. This argument works even in
dimension zero. See ScaleLayers, ScaleGraded and ScaleWord.

<a id="i-doubling-on-a-ray"></a>

## Paper I §2, le:scaling, doubling on a ray

Once the first error is sublinear there is a direct proof on rays.
Write \(b\) for the logarithmic cocycle, \(w_n(X)\) for
\(\delta_{2^{-n}}b(\exp(2^n X))\). In weight \(j\ge2\) the
doubling formula gives two copies of \(w_{n,j}\), one translated
by a measure-preserving map, and a polynomial in the lower weights
and \(2^{-n}\), all multiplied by \(2^{-j}\). The polynomial is
zero on the diagonal, since a point multiplied by itself doubles in
logarithmic coordinates. If all lower components converge to
deterministic limits, Hölder makes this term tend to zero in every
finite moment. The two copies contribute at most \(2^{1-j}\) times
the preceding norm. Iteration gives convergence to zero, locally
uniformly in \(X\). This avoids differentiating any random field
in the higher weights.

For the initial bound it suffices to have joint measurability and
finite moments at each fixed endpoint. To bound a prescribed moment
of \(b(h)\), choose a sufficiently high input exponent for the
polynomial \((x,y)\mapsto\log(\exp(-x)\exp y)\). The level sets
where \(b(g^{-1})\) has bounded input norm are measurable and exhaust
the group. One has positive Haar measure, so Steinhaus gives a
neighbourhood of the identity in its difference set. There each
\(h\) can be written \(g^{-1}k\) with the norms of \(b(g),b(k)\)
bounded at the chosen exponent. Apply the cocycle identity and
translate the local bound. No uniform exceptional set of sample
points is needed.

<a id="i-weak-maurer-cartan-identity-after-gauging"></a>

## Paper I §2, eq:coc and changes of gauge

Here is a direct proof of the weak Maurer–Cartan equation which also
works for the gauged cocycle. It only uses the derivative of the
logarithm at the identity along each exponential line in every finite
moment. For a gauge this differentiability follows from the graph
hypothesis. The difference quotient of a translate is an average of
translates of the derivative. Its higher norms are bounded, so strong
differentiability in the second moment suffices by interpolation.
The chain rule for a polynomial follows by extending its directional
difference quotient polynomially over zero and applying Hölder.

Write \(B(g)=\log\coc(g)\), \(U=\Theta_{\Ad_g Y}\) and
\(V=S_g\Theta_Y\). Denote by \(\psi(b)\) the derivative at zero of
\(z\mapsto\log(\exp b\exp z)\). Set
\[
 R(g)=[B(g),U]+(\psi(B(g))-1)(V-U).
\]
For \(h=\exp(s\Ad_g Y)\) the identity \(hg=g\exp(sY)\) gives
\[
 S_h B(g)=\log\bigl(\coc(h)^{-1}\coc(g\exp(sY))\bigr).
\]
The two factors before inversion have left velocities \(U,V\).
Differentiation at zero gives
\(D_{\Ad_g Y}B(g)=V-U+R(g)\). In particular all these
directional derivatives exist in the second moment at each fixed
endpoint.

Take \(g=\exp(tX)\). As \(t\to0\), \(B(g)/t\to\Theta_X\)
and \(U,V\to\Theta_Y\) in all finite moments. For the translated
term use strong continuity in the second moment and interpolation.
Since \(\psi\) is polynomial and \(\psi(0)=1\), it follows that
\(R(g)/t\to[\Theta_X,\Theta_Y]\). For each scalar coordinate and
smooth test vector \(u\) we have
\[
  \langle B(g),D_{\Ad_g Y}u\rangle
  +\langle\Theta_Y,S_{g^{-1}}u\rangle
  -\langle U,u\rangle+\langle R(g),u\rangle=0 .
\]
Differentiating at zero gives the stated weak equation, with the
bracket in the order \(X,Y\). This argument does not require either
of the velocities to have second derivatives. Smoothing is still
useful for the later applications of Stokes. See VelocityLimits,
GaugeVelocity, VelocityPolynomial and VelocityMC.

<a id="i-moment-transfer"></a>

## Paper I §§3–4, prove the moment estimates on the probability space

The following is a self-contained alternative for eq:transfer and
eq:trunc. It uses the geometry of the free boxes only to compare
kernels. In particular it works for arbitrary images of the letters.
It is longer than retaining the familiar covering and decomposition
arguments in §3.

Take finite sets of scales. Write \(A_i\) for symmetric positive
averages on suitably enlarged boxes, with uniformly bounded mass.
The box product inclusion gives \(A_i A_j\le C A_{j+d}\) on positive
functions for \(i\le j\), for some fixed \(d\). For \(v_i\ge0\) put
\(B=\sup_k\|\sum_i A_{i+k}v_i\|_2\). This is finite. Expand the
square for a fixed \(k\), order the indices and use the product
bound. The result is
\[
 B^2\le 2C\big\|\sum_i v_i\big\|_2 B .
\]
By duality the maximal function \(M f=\sup_i A_i|f|\) is bounded
on \(L^2\), hence uniformly on \(L^p\) for \(p\ge2\) by the mass bound.
Using the common shift in this argument avoids any assumption that
the finite set of scales is closed under enlargement.

Let \(H\) be the square function of the outputs or the maximum of
the absolute values of their tail sums. Use the following input sizes
\(X\).

* For \(T_i v\) with mean-zero kernel use \(|v|\).
* For \(T_i v_i\) on the diagonal, or for the tails of
  \(\sum T_i^*v_i\) with mean-zero kernel, use the pointwise
  \(\ell^2\) norm of the inputs.
* For \(T_i\sum_{j\le i}v_j\) with mean-zero kernel use
  \(\sum_j|v_j|\). The same input size works for a sum with positive
  kernels, by the dual maximal estimate at \(p=2\).

In each case \(\|H\|_2\le C\|X\|_2\) holds also after restriction of
the inputs to any event. For the diagonal this is immediate. For the
square function on one input and its adjoint use cancellation and
Schur's estimate as in §3. For the maximum of adjoint tails use
[the comparison in §4](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/returns.tex#L398) at
\(p=2\), where only the preceding maximal inequality is needed.
Duality gives the estimate for the partial sums inside \(T_i\).

Fix \(t>0\) and put \(E=\{H+CMX>t\}\). If the tail beginning at \(i\)
exceeds \(t\), restricting the input to \(E\) leaves the \(i\)-th
output unchanged there. Indeed, compare the tail at the given point
with its value at a point sampled by the \(i\)-th kernel. The variation
of the \(j\)-th term for \(j\ge i\) is at most
\(C2^{-(j-i)a_{\min}}MX\) at the sampled point. This follows by
translation of the larger kernel. Summing shows that the sampled point
lies in \(E\), up to null sets. For the square function use the norm of
each tail. Starting with any tail above \(t\), stop at the first one
of size at most \(t\), allowing the empty tail. The intervening terms
agree with the restricted terms. Their norm is at most twice the
restricted maximal output. Thus
\[
  \int (H-t)_+^2\le C\int_E X^2 .
\]
For \(p>2\), integrate with weight \(t^{p-3}\) and use Hölder to obtain
\[
 \|H\|_p^p\le C p^2\|X\|_p^2
       \big(\|H\|_p+C\|MX\|_p\big)^{p-2}.
\]
If \(\|H\|_p>pC\|MX\|_p\), division costs at most
\((1+1/p)^{p-2}\le e\). In either case the bound is \(O(p)\|X\|_p\).
Use bounded inputs first, then density. Duality, including the positive
sum estimate, gives the conjugate exponents of eq:transfer.

See [the shift](QINilpotent/PaperI/ListPeak/Averages.lean),
[the maximum](QINilpotent/PaperI/ListPeak/Maximal.lean),
[the restricted estimates](QINilpotent/PaperI/ListBand/Restricted.lean),
[truncation](QINilpotent/PaperI/ListBand/Truncated.lean),
[the stopping argument](QINilpotent/PaperI/ListTail/Change.lean),
[restriction to the level set](QINilpotent/PaperI/ListBand/Layer.lean)
and [the resulting estimate](QINilpotent/PaperI/ListLevel/Estimate.lean).
The formal proof implements the last integration by a level estimate
with a slightly enlarged threshold.

<a id="i-localisation"></a>

## Paper I §3, the order bound in le:heat

One needs to distinguish an estimate on tests with vanishing moments
from square integrability of every pairing. For instance, multiply Haar
measure by a finite random variable of infinite variance. All tests of
integral zero give zero, but testing against a function of mass one does
not give a vector of \(L^2\). The distinction first arose in the Lean
proof, which used such vectors in the passage from long derivatives to
high tests. The statement of the manuscript needs no change.

The following argument is useful if one makes this passage in \(L^2\).

> First estimate the long right derivatives. Only at this stage localise
> the random distribution, separately at each scale. Choose a measurable
> strictly positive factor \(a_n\) making all compact pairings square
> integrable. Multiply every majorant \(B_n\) by this same \(a_n\).
> Reconstruction on the fixed compact set uses addition and multiplication
> by deterministic constants. One can therefore cancel \(a_n\) before
> taking any moment norm. In particular no integrability of the original
> order bound is needed.

For the choice of factor one need not even assume the random bound
measurable. Fix a scale and a Schwartz seminorm \(s\) controlling the
order. Take a measurable hull \(U_k\) of the set on which all pairings
have modulus at most \(k s(\varphi)\). For each fixed test, its inequality
holds almost everywhere on \(U_k\), by minimality of the hull modulo
null sets. Use \(a_n=1/(1+k)\) for the least such \(k\) with
\(\omega\in U_k\), and put \(a_n=1\) off the union. One only needs this
conclusion separately for each test in forming the vectors. The
simultaneous estimate at the end follows by density and continuity.

See [Localise.weight](QINilpotent/PaperI/HeatRandom/Localise.lean),
[Localise.represent](QINilpotent/PaperI/HeatRandom/Represent.lean),
[transport of bounds](QINilpotent/PaperI/HeatRandom/Scale.lean) and
[Localise.recover](QINilpotent/PaperI/HeatRandom/Recover.lean).
The factor is introduced after [Heat.long_words](QINilpotent/PaperI/EstimateHeat/Invert.lean).
Introducing it earlier could destroy the exact scaling of the distribution.

<a id="i-uniformity-by-sampling-jets"></a>

### Uniformity of the kernels

Here is a real-variable alternative to the Fourier series in the draft.
It preserves the prescribed moment conditions at every stage.

> Sample a finite jet on a mesh of width \(\delta\) covering the compact
> support. Choose tests in the given family whose sampled jets form
> a basis of the span and whose determinant in that span is greater in
> modulus than half the supremum. Cramer's rule bounds all coefficients
> by two. The error still has the prescribed moments. Its low seminorm
> is bounded by the high seminorm times \((2\delta)^h\), since the
> sampled derivatives vanish. Here \(h\) is the number of extra derivatives.
> Iterate on the family of errors, squaring the mesh width at each stage.
> The number of selected tests at stage \(n\) is \(O(\delta_n^{-\dim F})\).
> Taking \(h=6(\dim F+1)\) makes the sum of the low seminorms, counted
> with the coefficient bounds, finite. Summing the absolute values of
> the pairings gives the required common majorant.

The argument covers the single-scale and square-function estimates.
See [selection](QINilpotent/PaperI/AuditUniform/Determinant.lean),
[approximation](QINilpotent/PaperI/AuditUniform/Approximation.lean),
[the numerical bounds](QINilpotent/PaperI/AuditUniform/Schedule.lean) and
[Uniform.high_iff](QINilpotent/PaperI/AuditUniform/Theorem.lean).

<a id="i-symmetrise-a-word-expression"></a>

### Formal adjoints

The journal theorem is applied to an expression fixed under formal
adjunction in the free associative algebra. An operator can of course
be formally self-adjoint in the enveloping algebra without this being
true of the chosen expression. The following justifies the convention.

> Replace the expression \(P\) by \((P+P^*)/2\). The imaginary part of
> the quadratic form evaluated on \(\varphi+i\psi\) gives symmetry on
> compact tests. Hence the replacement leaves the differential operator
> unchanged there, and by transposition on the Schwartz space. To check
> the derived actions, cut off a matrix coefficient of a smooth vector
> near the identity. Applying a word and evaluating there gives the
> corresponding matrix coefficient of the derived word. Thus the
> replacement leaves every derived action unchanged.

This is proved in [Adjoint](QINilpotent/PaperI/HeatSymmetry/Adjoint.lean),
[Coefficient](QINilpotent/PaperI/HeatSymmetry/Coefficient.lean) and
[Symmetrise](QINilpotent/PaperI/HeatSymmetry/Symmetrise.lean).
[Heat.inversion_positive](QINilpotent/PaperI/HeatSymmetry/Theorem.lean)
therefore covers arbitrary presentations of the operator.

<a id="i-heat-octaves"></a>

## Paper I §3, telescope the heat identity on long right derivatives

Here is an alternative to the Taylor expansion at large times. For
a density \(H\) write \(H_R=(\delta_R)_*H\), and set
\(G=\int_1^{2^d}h_t\,dt\). The heat equation gives
\[
  (h_1)_R-(h_1)_{2R}=R^d\mathcal P G_R .
\]
First test against \(D^R K\), where \(D^R\) is a long word of right
derivatives of weighted degree \(\lambda\). The superscript distinguishes
right derivatives from left ones. The word is fixed as the radius varies.
Telescope \(\langle w_n,D^R(K*(h_1)_R)\rangle\) over \(R=2^j\),
\(j\in\mathbb Z\). Its difference at consecutive radii is
\[
 R^d\langle v_n,D^R(K*G_R)\rangle .
\]
For \(R<1\) this costs \(O(R^d B_n)\) by eq:schwartz. For \(R\ge1\)
use
\[
 D^R(K*G_R)=R^{-\lambda}\big(D^R(K_{1/R}*G)\big)_R.
\]
The cost is now \(O(R^{J-\lambda}B_{n+j})\). Both families of tests
before the large dilation have bounded Schwartz seminorms, by convolution
with a density dilated by a factor at most one. The long derivative
ensures the required cancellations, by integration by parts on
polynomials.

Take \(\lambda>J\) and larger than the growth exponent of the dilation
on the fixed order seminorm of \(w_n\). The same rescaling with \(h_1\)
in place of \(G\) then makes the final pairing tend to zero for each
fixed \(n\), almost surely. At the small end use the approximate
identity. Sum the geometric bounds and recover the high tests by the
right derivative decomposition with [localisation](#i-localisation)
if needed.

See [the heat primitive](QINilpotent/PaperI/EstimateHeat/Primitive.lean),
[the scalar estimate](QINilpotent/PaperI/EstimateHeat/Scalar.lean),
[the terminal term](QINilpotent/PaperI/EstimateHeat/Tail.lean)
and [the square estimate](QINilpotent/PaperI/EstimateHeat/Word.lean).

<a id="i-pairings"></a>

## Paper I §§3–4, regularity of the inputs

For le:char and le:monic there is no need to assume a moment bound on a
distribution paired with tests of low cancellation. Perform the algebra
on the space of linear pairings, taking the quotient by the subspace
satisfying the high estimate. Precomposition by an invariant derivative
preserves this subspace. Indeed on a compact support its transpose
costs finitely many derivatives, and maps the required cancellation
conditions to finitely many such conditions. The same applies to
multiplication by a polynomial. See [the subspace](QINilpotent/PaperI/AuditSystems/Bounds.lean),
[the action](QINilpotent/PaperI/AuditSystems/Action.lean) and
[the two criteria](QINilpotent/PaperI/AuditSystems/Theorem.lean).

The two return arguments have different regularity requirements. For
th:return, differentiability along the generator flows already gives
continuity. On any compact word ball the graph of the increment is
the image of a compact set of word parameters under the continuous
map given by the increment law. Projecting the graph to the ball is
a continuous bijection from a compact space to a Hausdorff space.
See [continuity](QINilpotent/PaperI/AuditReturn/Continuity.lean) and
[the return theorem](QINilpotent/PaperI/AuditReturn/Theorem.lean).

For le:drift, specify that the displayed pairings exist. The following
insertion allows one to work with a continuous increment even when
the original increment has no continuous representative.

> Pull \(k\) back to the free group. By a partition of unity choose a
> continuous \(K\) whose value at \(g\) is a convex combination of
> \(k(gu)\) for \(u\) in a fixed unit neighbourhood. The increment
> law gives \(K-k=O_p(r^{a-\epsilon})\) on the box. Indeed \(k(u)\)
> is bounded in the required norms by the old bound at unit scale,
> and the other error is the two-box defect. The same argument on
> a larger box controls the change of defect. This replacement
> preserves the bounded high estimate by integration against the
> compact tests. Any conclusion for \(K\) thus gives the same
> conclusion for \(k\).

See [the convex approximation](QINilpotent/PaperI/AuditDrift/Approx.lean),
[high tests](QINilpotent/PaperI/AuditDrift/High.lean) and
[le_drift](QINilpotent/PaperI/AuditDrift/Theorem.lean).

<a id="i-return-difference"></a>

## Paper I §4, identify the invariant limit by differences

One can use the second moment alone to identify the limit. Fix \(t\)
and write \(U=S_{\exp(tX_j)}\). Repeated integration of the derivative
along the flow gives
\[
 \|(U-I)^bR_{i,n}\|_2\le |t|^b\|D_{X_j}^bR_{i,n}\|_2\longrightarrow0
\]
for \(b\) sufficiently large. Thus \((U-I)^b\) kills the limit.
The range of \(U-I\) is orthogonal to the fixed space, so \(U-I\)
itself kills the limit. This works for each \(j,t\). Continue with
centring as in the draft. See [the difference estimate and the limit](QINilpotent/PaperI/ReturnFixed/Differences.lean).

<a id="i-averaging-the-split-defect"></a>

## Paper I §4, le:replacement

An alternative to the random grid uses only the split defect
\(E(s,t)=A(s+t)-A(s)-S_s A(t)\). Write \(P_t x=\int_0^t S_u x\,du\) and
\[
 R_h(t)=h^{-1}\left(P_t A(h)+(1-S_t)\int_0^h A(u)\,du\right).
\]
Integration in each argument gives
\[
 h(A(t)-R_h(t))=\int_0^t E(u,h)\,du-\int_0^h E(t,u)\,du.
\]
Thus \(h\) comparable to \(t\ge1\) gives the desired error. Doubling a window gives
\[
 R_{2h}(t)=R_h(t)+P_t\frac{E(h,h)}{2h}
       +(1-S_t)\frac{1}{2h}\int_0^h E(u,h)\,du.
\]
The boundary terms up to scale \(t\) sum to \(O_p(t^\gamma)\).
The series \(H=A(1)+\sum_{j\ge0}2^{-j-1} E(2^j,2^j)\) converges in
all finite moments. Its tail beyond scale \(t\) costs \(O_p(t^{\gamma-1})\).
This gives the same stationary replacement without choices at the ends
of an interval. See [the doubling identity](QINilpotent/PaperI/AreaReplacement/Double.lean).

<a id="i-affine-test"></a>

## Paper I §4, subtract the first moments from a single translate

Keep the definitions of \(c_n,A_{i,n}\) and \(U_n\). The kernel
\[
 \varphi(y^{-1}\,\cdot)-\varphi+\sum_i \xi_i(y)D_i\varphi
\]
has zero mass and first generator moments. Indeed, translation adds
\(\xi_j(y)\) to the \(j\)-th moment and integration by parts subtracts
exactly that quantity. On compact sets of \(y\) the supports lie in a
common compact set and the seminorms are uniformly bounded. Pairing
with \(u_n\) gives
\(U_n(y)-c_n-\sum_i\xi_i(y)A_{i,n}\). This yields the square estimate
directly, since \(c_n\) is already square. Resume the proof at the
integration of the squares. See [the kernel](QINilpotent/PaperI/AreaAffine/Correction.lean)
and [the expansion](QINilpotent/PaperI/AreaAffine/Expansion.lean).

<a id="paper-i-geometry"></a>

<a id="i-constancy-of-the-relative-gauge"></a>

## Paper I §5, le:least, constancy of the relative gauge

An alternative to the bounded polynomial argument avoids choosing a common null set for the cocycle and all the flows. Write \(z=\log(b_0^{-1}b_1)\), let \(\alpha,\beta\) be the two velocities and let \(I=N+N'\). Along one direction the logarithmic derivative of the translated \(z\) is
\[
 [z,\alpha]+\psi_z(\beta-\alpha),
\]
where \(\psi_z\) inverts the left logarithmic differential. Differentiate the exact identity for the relative gauge in all finite moments.

Write \(F_j\) for the central filtration, starting with the whole algebra. If \(z\) agrees with its mean modulo \(I+F_j\), this derivative is constant modulo \(I+F_{j+1}\). Indeed, replacing the velocities by their means costs a term in \(I\), and replacing the middle letter \(z\) in the translated product by its mean changes the nonlinear part only in \(I+F_{j+1}\). Differentiate this congruence in the closed subspace. Every scalar row killing \(I+F_{j+1}\) now has constant derivatives. Their expectations vanish by stationarity. The row is fixed, hence constant by ergodicity. A finite basis of rows gives the next step. At the end \(z-\mathbb E z\) lies in \(I\) almost surely.

This proof is checked in [Attainment/Relative](QINilpotent/PaperI/Attainment/Relative.lean) and [RelativeGauge/Compare](QINilpotent/PaperI/RelativeGauge/Compare.lean). It uses the same stationarity and nilpotence hypotheses as the manuscript.

<a id="i-comparison-on-two-rays"></a>

## Paper I §5, le:conj, a comparison on rays

The strict gain in the first assertion admits a proof without high tests. It uses two lengths as in the manuscript and yields no claim about the optimal power. This argument also gives a gain on every source bracket \([X,Y]\) with \(Y\in\mathfrak d\).

Fix \(X\) ambient, \(Y\) inner, a row \(\lambda\), and put \(x_t=\exp(tX),\,y_s=\exp(sY)\). Write
\[
  Y_j=(\operatorname{ad}X)^jY/j!,\qquad \lambda_j=\lambda\rho_X^j/j!.
\]
For \(t,s\ge1\) the forward identity gives
\[
 \lambda f\!\left(\exp\sum_j st^jY_j\right)
   = S_{x_t}\sum_j t^j\lambda_j f(y_s)+O_p(t^B).
\]
Indeed the left side is the increment on \(x_ty_sx_t^{-1}\). The row action on \(D\) is trivial, so the two end pieces have the same norm, bounded by the polynomial estimate on the short segment \(x_t\). All sums terminate.

Prove by descending induction on \(b\ge1\) that both \(\lambda f(\exp(sY_b))\) and \(\lambda_b f(y_s)\) have powers strictly below one. Set \(s=r^A\), \(t=qr\) for \(q=1,2\), with \(A\) large. Write \(h=A+b\). Each term of degree above \(b\) has cost \(<h\) by induction, including on the left when evaluated on its own flow. Degrees below \(b\) have that cost by the raw linear bound. Choose \(A\) so that \(B<h\) as well.

Here is the point about the left side. Families of elements of \(D\) on which \(\lambda f\) has cost \(<h\) form a subgroup under pointwise multiplication. The logarithmic directions whose entire lines lie in this subgroup form a Lie subalgebra. If \(u=st^bY_b\) and \(v\) is the sum of the other letters then, for sufficiently small \(\epsilon>0\), this subalgebra contains \(r^{-\epsilon}u\) and \(r^{j\epsilon}v\) for every \(j\) up to the class. Thus it contains \((\operatorname{ad}u)^jv\), and the subgroup contains \(\exp(-u)\exp(u+v)\). For the last implication take the largest subalgebra of these directions stable under \(\operatorname{ad}u\), then adjoin \(u\). The quotient by the stable subalgebra is abelian. To justify these statements for arbitrarily many scales, the Lie algebra generated by a fixed finite list of families is finite-dimensional by nilpotence. Finitely many evaluations distinguish its elements and give a finite-dimensional group calculation. The construction is in [Families](QINilpotent/PaperI/Families/Transfer.lean) and [LengthCost](QINilpotent/PaperI/LengthCost/Principal.lean).

Take norms in the displayed formula. For \(F_p(z)=\|\lambda f(\exp(zY_b))\|_p\), \(G_p(z)=\|\lambda_b f(y_z)\|_p\), this gives
\[
 |F_p(q^b r^h)-(qr)^b G_p(r^A)|\le C_p r^{h-\delta}
\]
with some fixed \(\delta>0\). Comparing \(q=1,2\), the ratios \(F_p(z)/z\) at \(z\) and \(2^b z\) differ by at most \(C'_p z^{-\delta/h}\). They tend to zero by intrinsic scaling. Summing from infinity proves the gain for \(F_p\), then substitution proves it for \(G_p\). All constants retain polynomial dependence on \(p\). This is [Comparison.gains](QINilpotent/PaperI/ConjugationPower/Descend.lean) applied in [conjugation_gain](QINilpotent/PaperI/ForwardConjugation/Compare.lean), with the actual inner row in [action_gain](QINilpotent/PaperI/ForwardConjugation/Actual.lean).

<a id="i-transport-on-the-inner-subgroup"></a>

## Paper I §5, le:transport, a direct proof with two lengths

Keep \(A'\subset B'\), \(M=L(A')\), \(M'=L(B')\) and \(\omega=l\beta\) with \(\omega(M,A'+M')=0\). Work on the actual inner subgroup. Write \(a_g\) for the first marking, \(f_g\) for the first error, \(u_g\) for the logarithm of the cocycle. Extend the chosen second projection linearly to \(N\) and compose with \(l\) to obtain \(q\). Put
\[
 K_g=q(u_g)-\tfrac12\omega(a_g,f_g),\qquad
 P(g,h)=\omega(f_g+\tfrac12a_g,a_h).
\]
The two-step [product formula](QINilpotent/PaperI/MotionLog/Equation.lean) gives
\[
 K_{gh}=K_g+T_gK_h+P(g,h)+\tfrac12\omega(f_g,T_gf_h).
\]
The deterministic part of \(P\) accounts for the bracket of the markings. No second reference homomorphism has to be chosen. The term \(P\) is additive on the right and a cocycle on the left.

Choose \(0<d<b<1\) with \(d\) at least the two strict exponents off \(M,M'\). Let \(x=\exp(rX)\), \(y=\exp(r^bY)\) with \(aX\in A'\), \(aY\in B'\). Set \(H=1+b\). Each word has marking of cost one and of cost \(b\) off the line through \(aX\). Its first error costs one, \(b\) off \(M\), and \(d\) off \(M'\). Consequently the last term above costs at most \(\max(1+d,2b)<H\). Indeed, a factor in \(M\) pairs only with the part off \(M'\), and two remaining factors each cost at most \(b\). The term \(P\) costs at most \(H\) since the long marking line is isotropic and annihilates \(M\). On the two diagonals it costs strictly less.

The values \(K_x,K_y\) also cost strictly less. Along the long flow the diagonal error in the formula for \(K(2t)\) costs \(1+d\) for \(t\ge1\) and is \(O(t^2)\) for \(0<t\le1\). Along the short flow use \(d=1\) in these estimates before changing scale. In either case
\[
 \|K(2t)\|_p\le 2\|K(t)\|_p+C_p t^{1+d}.
\]
The velocity gives an \(O_p(t)\) bound near zero. Iterating downwards gives a bound by \(C'_p(t+t^{1+d})\) for all \(t>0\). The coefficients are polynomial in \(p\). The initial neighbourhood may depend on \(p\). See [MotionRay](QINilpotent/PaperI/MotionRay/Dyadic.lean).

Now take the space of families of cost at most \(H\) modulo those of strictly smaller cost. On this quotient \(K_{gh}=K_g+T_gK_h+P(g,h)\) on the group generated by \(x,y\), and \(K_s=P(s,s)=0\) for each letter \(s\). Every shift has the following property, with \(\Delta_s=T_s-1\).
\[
 \Delta_s^2 v=0\quad\Longrightarrow\quad\Delta_s v=0 .
\]
Indeed \(n\|\Delta_s v\|_p\le 2\|v\|_p+n^2\|\Delta_s^2 v\|_p\) on representatives. Choose \(n\) of order \(r^\delta\) with \(\delta>0\) smaller than the saving on the second difference.

Here is the algebraic step. For \(z\) satisfying \(P(\cdot,z)=0\), prove by induction up the upper central series that \(K_z\) and each \(P(z,s)\) are fixed by both letters. Write \(sz=zsc\), so the commutator \(c\) lies one step lower and \(P(\cdot,c)=0\). Comparing the two sides first in \(P(\cdot,s)\), then in \(K\), gives
\[
 \Delta_s P(z,s)=P(c,s),\qquad
 \Delta_s K_z=P(z,s)+K_c-P(s,z).
\]
The first right hand side is fixed by induction. Hence \(P(z,s)\) is fixed by \(s\). The second right hand side is now fixed by \(s\) too, whence \(\Delta_s K_z=0\) and \(P(z,s)=-K_c\), fixed by both letters. The same two comparisons with \(z\) itself a letter give \(P(s,z)=P(z,s)+K_c\), fixed by \(s\). Thus [doubling](QINilpotent/PaperI/TwoLetters/Doubling.lean) gives \(P(s^2,z)=2P(s,z)\).

On lifting to representatives the deterministic terms cancel. Dividing by the other length gives a strict power saving on the doubling error in the row \(\omega(f_s,aZ)\), with \(Z\) the direction of the other letter. Sum towards infinity using the qualitative sublinearity on that flow. Both rows therefore have a strict gain. Varying both lifts, including the kernel of the marking, gives \(\omega(M,B')=\omega(A',M')=0\). This proves [le:transport](QINilpotent/PaperI/MotionOver/Theorem.lean) by duality.

<a id="i-asymmetric-weights-without-curve-selection"></a>

## Paper I §6, asymmetric weights without curve selection

The following replacement for the moving-frame argument proves the same
asymmetric assertion for every real \(0<\theta<1\). It also gives invariance
under every linear symmetry of the zero relation of \(T\). No choice of a
maximal compact subgroup or real algebraic curve is needed. The price is
a finiteness argument, followed by Brouwer on the jumps of a filtration.
See [FlagRigidity](QINilpotent/PaperI/FlagRigidity/Finite.lean) and
[FlagFixed](QINilpotent/PaperI/FlagFixed/Asymmetric.lean).

A height \(b\leq 1\) takes finitely many values, with \(b(0)=1\) and linear
upper spaces. Allow a second function \(a\) which can omit some jumps,
so \(a(x)-a(y)\leq\max(0,b(x)-b(y))\). Suppose
\[
 b(x)+\theta(a(y)+a(z))\leq 1\quad\text{if }T(x,y,z)\ne0
\]
with equality on some such pair whenever \(b(x)<1\).
First we prove that only finitely many upper spaces occur, even as all
three of \(b,a,\theta\) vary. Choose a basis \(e\) adapted to \(b\), for
instance by maximising its total height. Mark an upper space and record
its dimension, its set of basis indices and the set \(D\) of triples
of indices for which the displayed inequality fails. All these records
take only finitely many values.

Let \(P\) project the space of columns onto those \(u\) with
\(b(u_i)\ge b(e_i)\) for every \(i\). For each \(u\) consider the linear map
\[
 L\longmapsto
 (PL,\big[T(L,u,u)+T(Pu,L,u)+T(Pu,Pu,L)\big]_D).
\]
Here the brackets mean restriction to the triples in \(D\). At \(u=e\)
this map is injective by the largest drop argument in the manuscript.
Indeed choose \(i\) maximising \(d=b(e_i)-b(L_i)>0\) and take a pair of
basis vectors detecting \(L_i\). Such a pair exists by expansion in
an adapted basis and the upper bound. The last two terms vanish since
their drops are at most \(\theta d<d\). Thus every column respects the
levels and \(PL=L\).

A non-zero minor gives a polynomial test, non-zero at \(e\), where
injectivity persists. On this open set, if \(T(u,u,u)\) vanishes on \(D\),
insert \(L=u-Pu\). The three terms telescope, giving zero since
\(Pu\) respects the levels. Thus \(Pu=u\). Any other frame with the same
record in this open set has its marked subspace contained in the original
one and hence equal to it. For each record, finitely many of the tests
have the same common zero set as all of them, by the ascending chain
condition on polynomial ideals. Their non-vanishing sets therefore
cover all those frames. This proves finiteness.

Let \(\mathcal S\) consist of all the possible upper spaces fixed by
every symmetry of the zero relation. For real coordinates \(u_S\) put
\(a(x)=[\sum_{S\ni x}u_S]_0^1\), where the brackets truncate to the unit
interval. Put
\[
 b(x)=\max\big(0,1-\max(\{0\}\cup
     \{\theta(a(y)+a(z)):T(x,y,z)\ne0\})\big).
\]
The trial \(a\) has finite range and is invariant. Trilinearity makes
\(b\) an invariant height. Send each coordinate to
\[
 J_b(S)=\max\big(0,\min_{x\in S} b(x)
               -\max(\{0\}\cup\{b(x):x\notin S\})\big).
\]
These expressions are uniformly Lipschitz in the coordinates and bounded
by one. Brouwer applies. The Lean proof derives this bounded fixed point
principle from the smooth degree homotopy of Paper II.

At a fixed point \(a\) is the sum of the selected jumps of \(b\).
Indeed the full sum recovers \(b\) by telescoping over the finite range.
Each jump is non-negative and its contribution is non-decreasing with
\(b\). Thus \(a\le b\), truncation in its definition is redundant, and
the required bound on differences holds. If \(T(x,y,z)\ne0\), interchange
the last two entries if needed to ensure \(T(y,z,x)\ne0\). When \(a(y)>0\)
we have \(b(y)>0\) and hence
\(\theta(a(y)+a(z))< b(y)+\theta(a(z)+a(x))\le1\).
For \(a(y)=0\) the strict bound follows from \(\theta<1\). Thus \(b>0\),
so it satisfies both the upper bound and the detection condition.
Every positive jump now occurs at an invariant possible upper space.
Consequently \(a=b\), as required.

<a id="i-rational-weights-and-invariance"></a>

## Paper I §6, the rational limit and invariance

A subsequential limit of the vectors of exponents suffices. For each of the
finitely many comparisons of coordinates, comparisons with one and
comparisons of asymmetric triple sums with one, a strict inequality at the
limit persists eventually. Thus in a single sufficiently late frame every
weak inequality and every equality holds also in the limit, now with the
symmetric sum. The frame need not converge.

To make the limit rational, list the exponents, the triple sums, zero
and one. Choose a rational linear functional on \(\mathbb R\) with values in
\(\mathbb Q\) positive on every strictly positive difference in the list,
and on one. In a Hamel basis this is a finite list of open conditions,
satisfied by the real coordinates of the identity map, so density gives
rational coordinates. Divide by the value at one. Applying the resulting
functional to the exponents retains their order and the required sums.
This avoids a determinant argument at a potentially singular parameter.

For a vector in the first slot, expand it in the chosen frame. Against any
pair of basis vectors giving asymmetric equality for that vector, all
non-zero contributions attain equality. Thus the leading tensor agrees
with the original tensor on that test, and has the same prelimit height
and detection property. Pulling that height back by any symmetry of the
leading tensor again gives an admissible height. The finiteness argument
above now implies that each upper space has finite orbit. On a connected
family the orbit is constant, since the condition that a given space maps
into another is closed and the dimensions agree. This proves the claimed
invariance for the coarser limiting flag. The largest drop argument also
gives its infinitesimal version directly.

<a id="i-surjectivity-by-degree"></a>

## Paper I §7, surjectivity in le:liftcone

To deduce that the bilipschitz self-embedding of the horizontal subgroup is onto, one can use the degree argument already needed in Paper II. The lower Lipschitz bound persists under all rescalings, hence at each Pansu differential. Such a differential is injective and is therefore bijective by finite dimension in exponential coordinates. Its signed degree is non-zero. The same lower bound confines the preimages of a compact test to one ball at every scale. The homotopy and stability of the signed integral therefore give the same degree for the original embedding, even before an inverse has been constructed. An omitted point has an open neighbourhood missing the image, since the embedding is proper. Translate the point to the identity and test there with a smooth kernel of mass one. This contradicts the non-zero degree. See [signed_embedding](QINilpotent/PaperI/ConeEmbedding/Degree.lean) and [embedding_onto](QINilpotent/PaperI/ConeEmbedding/Theorem.lean).

<a id="i-horizontal-lifting-by-subdivision"></a>

## Paper I §7, existence and stability of horizontal lifts

One may avoid solving a triangular system of differential equations. On a finite ordered set of times lift each increment of the first path by a single horizontal exponential. Its cost is at most a fixed multiple of the norm of the increment, by homogeneity and compactness of the unit ball. The triangle inequality gives the same Lipschitz constant on the entire sample. Translate the lift to start at the identity and pass to a limit over the finite subsets ordered by inclusion. Uniqueness follows from the constant right quotient of two lifts proved in Paper II. The same compactness argument therefore gives pointwise convergence of uniformly Lipschitz based lifts whenever their first paths converge pointwise. Applied in a horizontal subgroup, uniqueness identifies the intrinsic lift with its ambient image. See [CurveLift](QINilpotent/PaperI/CurveLift/Existence.lean).

<a id="i-inverse-over-the-ordinary-cone"></a>

## Paper I §7, inversion over the ordinary cone

A qualitative Lipschitz bound along each horizontal line suffices to prove a uniform bound once the first projection is uniformly Lipschitz. Apply the estimate for horizontal lifts to each such line, and compare the polygonal length with the chosen distance using compactness and dilation. In particular one need not assume continuity of the inverse. For injectivity, the kernel of any continuous homomorphism in these coordinates inherits an exponential chart on the kernel of its logarithm. A surjective continuous endomorphism is linear in this chart, hence injective by finite dimension. This works without commutativity of the kernel. See [FibreCover](QINilpotent/PaperI/FibreCover/Uniform.lean).

<a id="i-the-extension-as-a-quotient"></a>

## Paper I §7, the extension as a quotient

Write \(\pi:F\to H_U\) for the ordinary projection and \(a\) for the chosen reading of free cubic words. The diagonal subgroup of \(H_U\times J\) is obtained directly by dividing \(F\) by the exponential of
\[
  \{X\in\ker d\pi\mid a([v,X_2])=0\text{ for every }v\in U,\quad a(X_3)=0\}.
\]
It is a homogeneous ideal by the first three bracket formulae. Thus no coordinates on a complementary space in \(W_0\oplus\operatorname{Hom}(U,Z_*)\) are needed. The quotient retains the full ordinary group. The hypothesis that the ordinary cubic factors through \(a\) gives injectivity of the induced reading on the third layer. See [Extension](QINilpotent/PaperI/Extension/Reading.lean).

To descend the limiting lift, it is convenient to work on the whole relation subgroup at once. The logarithm there is linear by the fibre identity. Its component from degree \(k\) to degree \(m\) satisfies \(r^k\|b\|\le C r^m\) for every \(r>0\) and hence vanishes for \(k\ne m\). The cubic test therefore kills the third reading on every relation. The second reading is unchanged by conjugating a relation \(x\) by \(y\). Thus the third reading of \(\Xi(y)^{-1}\Xi(yx)\) is the negative of that second reading evaluated at \(p\Xi(y)\). Its norm is bounded independently of \(y\), whereas \(p\Xi(y)\) runs through the first stratum. The second reading vanishes too. See [FibreDegree](QINilpotent/PaperI/FibreDegree/Bound.lean).

<a id="i-bisection-of-the-logarithm"></a>

## Paper I §7, bisection of the intrinsic logarithm in le:path

The proof can work directly with the Baker–Campbell–Hausdorff law. Let \(q\) read the chosen component and let \(C\) be the whole first space for \(j=3\), the common kernel of the intrinsic triple for \(j=4\). Write \(F_1\) for the inverse image of \(C\) in \(N\). Put
\[
  F_3=\{z\in\gamma_3 N:q[N,z]=0\},\qquad
  F_2=\{w\in\gamma_2 N:[N,w]\subset F_3\}.
\]
Thus \([F_1,N]\subset F_2\) and \(q[F_1,\gamma_3 N]=0\). Jacobi gives \([F_1,\gamma_2 N]\subset F_3\) and \(q[F_2,\gamma_2 N]=0\). Split the logarithm successively at the first two layers, using precisely the sections in the formula for \(T_j\). Take the three components modulo \(F_i\), using the whole remaining tail at the third stage.

For \(\alpha=7/10\) the first of these three quantities has order \(\alpha\). The second has a quadratic defect in the first, hence order \(2\alpha\). The third has the defect of order \(3\alpha\) coming from products of these quantities, together with a term of order two from the two first lifts. At each step bisection suffices since the exponent exceeds one. In \(q\) the remaining terms, after the leading pairing and the actual triple are removed, have order at most \(\max(2,4\alpha)=14/5\). No estimate of the full fourth iterated integral is needed. The calculation is in [PathAlgebra](QINilpotent/PaperI/PathAlgebra/Top.lean) and [PathBounds](QINilpotent/PaperI/PathBounds/Top.lean).


For the comparison with the horizontal lift, first compare the second action on the whole of \(E\). If \(B\) denotes the action for the lift, the quantity to estimate is
\[
   \mu(\,\cdot\,,L_2)|_E-B\circ(\pi_1|_E).
\]
Its defect is \(O_p(R^{2-\nu})\) by the first comparison and tensor descent. Bisection gives the same estimate for the quantity itself. Restricting along the section gives the second coordinate claimed in the text. In the top defect one may now evaluate on \(s_*\) itself. The leading pairing has error of order \(3-\nu\) by the previous estimate and the first comparison. The actual triple has the same error by multilinearity. Choose \(\nu\le 1/5\) and bisect once more. This avoids applying an identity proved on \(\beta(E,E)\) to the entire second coordinate. See [PathComparison](QINilpotent/PaperI/PathComparison/Leading.lean).

<a id="i-nets-without-iterated-integrals"></a>

## Paper I §7, le:nets — an alternative to estimating iterated integrals

The proof needs an inverse polynomial parameter mesh giving bounded output error. A square-root modulus on normalised paths suffices. Here is a direct proof. Take two based \(1\)-Lipschitz lifts \(f,g\) with first projections at distance at most \(\varepsilon\) on \([0,1]\). For \(t-s=h\le1/2\) put \(a=f(s)^{-1}f(t)\) and \(b=g(s)^{-1}g(t)\). The first projection of \(ab^{-1}\) has norm at most \(2\varepsilon\), and its Carnot distance to the identity is at most \(2h\). Homogeneity bounds the logarithm in all higher layers by \(O(h^2)\). Inserting this factor between \(f(s)\) and \(g(s)^{-1}\) changes the logarithm by \(O(\varepsilon+h^2)\), since the product law is smooth on compact sets. The result is the logarithm of \(f(t)g(t)^{-1}\). Sum on \(N\ge2\) equal intervals and multiply on the right by \(g(1)\). The endpoint logarithms differ by at most \(C(N\varepsilon+1/N)\). This is [curve_compare](QINilpotent/PaperI/NetCurve/Compare.lean). It gives the needed modulus in every layer at once.

<a id="i-normal-periods-before-the-quotient"></a>

## Paper I §8, normal periods in the qualitative cone lemma

The proof of le:qual can stay in the original group once the displacement
span \(P\) is known to satisfy \(\mathcal T(P,U,P)=0\). The passage to
the common quotient is only needed to obtain this last assertion. In the
linear contact equations, a pure power killing the third coordinate gives
a pure power killing each scalar reading of \(\mathcal T(a,b,u)\). This
follows by commuting the power past the two letters. The readings are
globally Lipschitz. Moving test functions give affine dependence on every
parallel line. Dilation down by the length of a line segment makes its two
fixed base points coalesce, so the slopes agree. Normalisation at the
identity gives zero slope. Thus \(u\) is invariant modulo \(C\) along
the normal closure. This is precisely what the second equation needs.

There is a shorter argument for the next two coordinates than computing
a polynomial in the conjugated infinitesimal generator. Suppose the
derivatives of one coordinate \(f\) are invariant along the normal
subgroup \(I\). Then \(f(hg)-f(g)=f(h)\) for \(h\in I\), by horizontal
generation and \(f(1)=0\). On a homogeneous one-parameter subgroup of
degree \(j\) in \(I\), additivity gives
\(f(\delta_r h)=r^j f(h)\). For a coordinate of degree \(k\) the left
side is \(O(r^k)\) at all scales and \(o(r^k)\) at zero, using the
normalised differential. Consequently \(f(h)=0\), for all \(j\).
The homogeneous directions span the ideal, so the closed kernel contains
the whole subgroup. Apply this first to the second-coordinate readings
and then to the third coordinate. This also proves normal invariance in
the case of a zero third tensor.

<a id="i-interpolate-columns-in-place-of-minimising"></a>

## Paper I §8, pr:boxes — replace the minimiser by interpolation

Fix a linear projection off \(C\) which preserves all weights. Such a projection is obtained by splitting \(C\) inside the space of weight one. Take the representatives of \(\bar U\) in its image. A rescaling of the adapted basis puts its unit segments in the box. For \(X\) on this box take the map
\[
  A_X e_j=\operatorname{pr}_{s_j} X(\exp e_j).
\]
It reproduces every block diagonal approximation. In particular
\(\|X-A_Xp_F\|_Q\le C_Q\|X-Ap_F\|_Q\)
for any block diagonal \(A\). Indeed the columns of \(A_X-A\) are the matching projections of \(X-Ap_F\) at the finitely many indicated points and \(p_F\) is bounded on \(Q\). This allows use of the interpolated error throughout. The doubling estimate and fixed-ratio estimates acquire a constant. The bound at the first crossing still tends to zero. At the final contradiction each matching component of the limiting displacement vanishes on the corresponding generator. Consequently a block diagonal linear displacement is zero. See [fit_bound](QINilpotent/PaperI/BoxWeights/Error.lean).

<a id="i-the-box-and-the-records-of-the-error"></a>

## Paper I §8, pr:boxes — choice of box and of records

The product description of the box is unnecessary. One may require \(d(1,Tw)\le R_*\) for every substitution \(T\) multiplying the weight spaces by scalars in \([-1,1]\). This gives a closed subset of a compact ball by taking the identity among the tests. The substitutions have a uniform Lipschitz bound by horizontal generation. Increasing \(R_*\) therefore includes any prescribed compact box, a neighbourhood of the identity and the desired generator segments. Composition gives stability. See [box_exists](QINilpotent/PaperI/BoxDomain/Exists.lean).

One can also avoid the auxiliary suprema. Let \(C>0\) be the constant for fixed aspect ratios. For each index \(n\), choose the lower threshold on \(H_0\) at least \(n\) and sufficiently large for all \(t=2^m\) with \(m\le n\). If the estimate fails, choose an \(H_0\) beyond that threshold and a sample for which the estimate with constant \(C\,2^{n\sigma/2}\) fails. For this same \(H_0\) and sample take the least index \(m\) of failure at any admissible radius and centre. Then \(m>n\). With \(t_n=2^m\) and \(\varepsilon_n=C\,2^{n\sigma/2}t_n^{-\sigma}\), the selected error exceeds \(\varepsilon_n\). We have \(\varepsilon_n\le C\,2^{-n\sigma/2}\) and \(t_n^\sigma\varepsilon_n\to\infty\). All earlier estimates hold at this same height and sample, which suffices since the comparison changes only the centre and scales. The additional freedom to change centre comes from treating the initial base as part of the sample and taking the further centres inside the free group. See [Box.records](QINilpotent/PaperI/BoxRecords/Theorem.lean).

<a id="i-cancel-along-a-ray"></a>

## Paper I §8, ordinary balls and cancellation on a ray

The growth estimate need only be strictly subquadratic. One can avoid comparing successive interpolating blocks. By uniform control of substitutions on the generators, the image of the reference box under relative rescaling by \((a,h)\), with \(h\le 1\), contains the ordinary ball of radius \(\rho ah\) for one fixed \(\rho>0\). Its inverse expands distances by at most \(C/(ah)\). Subtracting the interpolant at the original scale leaves, on this ball, some linear approximation to the divided increments with error bounded by the relative error times \(Ca\).

If an increment \(g(y)\) differs from a linear function of abelianisation by at most \(E\) on a ball containing both \(y\) and \(\delta_{1/b}y\), then
\[
  \|g(y)\|\le b\|g(\delta_{1/b}y)\|+(1+b)E .
\]
For \(a=16^j,\ h=2^{-j}\), we have \(E\le C32^j\) and radius \(\rho 8^j\). Induction with \(b=8\) bounds the divided displacement by \(C'32^j\) on these balls up to the last record scale. Since \(32<8^2\), this suffices. See `BoxBalls/Cancel.lean` and `BoxBalls/Growth.lean`.

<a id="i-use-fixed-inward-scales"></a>

## Paper I §8, fixed inward scales

After the outward estimate, compare at \(a=32^{-j}\) and \(h=2^{-j}\). This choice is admissible whenever \(0<\kappa\le 1/5\). For any fixed bounded change of the normalised centre, the extra cost times \(t\) is at most \(Crt^2\le C H_0^2\), which fits within the doubled allowance eventually. The comparison at \(j=0\) uses the doubled allowance as before. On the ordinary ball of radius \(\rho 64^{-j}\), the divided increment thus has a linear approximation with error \(O(32^{-j}2^{j\sigma})=O(16^{-j})\), for \(\sigma\le1\).

For \(j\ge m=\log_2 t\), take the negative of the original interpolant divided by \(\epsilon\) as linear approximant. The residual is bounded by the crude Lipschitz estimate \(Ct/\epsilon\) times the radius, hence by \(C\rho\,4^m64^{-j}\le C\rho\,16^{-j}\). This gives a common bound for all indices without any regularity of the interpolants. The cancellation above with \(b=1/64\) and induction from the local bound give increments \(O(16^{-j})\) at radius \(\rho64^{-j}\). Interpolation gives local Hölder exponent \(2/3\) for the ordinary metric. No chain of overlapping boxes or comparison of slopes is needed. See `BoxInward/Steps.lean`, `BoxInward/Below.lean` and `BoxInward/Holder.lean`.

<a id="i-test-just-the-triples-above-weight-two"></a>

## Paper I §8, testing only triples above weight two

With column interpolation the linear variation \(D\) is already strictly decreasing. The matching projections vanish on the basis by interpolation. Every higher projection on an input of lower weight vanishes by the factor \(t^{s-k}/\epsilon\) and ordinary compactness. In particular there is no need to change the approximant at the end.

Let \(B\) be the invertible block lift of the limiting interpolant. Substitute \((B^{-1}x,B^{-1}y,B^{-1}z)\) in the derivative equation above total weight two. This yields the infinitesimal equation for \(D B^{-1}\) and the original leading tensor. At or below weight two each summand vanishes separately by strict decrease. The infinitesimal flag argument now applies directly to \(D B^{-1}\), which makes \(D\) upper triangular. This contradicts strict decrease and the non-zero witness. This order of composition dispenses with the check of preservation of the kernel of the leading tensor, and with arbitrary linear combinations of cubic relations of weight two, in the proof of the box proposition. Only individual triple commutators above weight two are required. See `BoxCubic/Change.lean` and `BoxCubic/Flag.lean`.

<a id="i-linearise-before-taking-the-quotient"></a>

## Paper I §8, variations before taking the quotient

One can work throughout with the first three readings of the free group. For the lifted word \(F_i(w)\) and the model endpoint \(J_i(w)\), put \(r_i(w)=J_i(w)^{-1}F_i(w)\) and divide both higher readings of \(r_i(w)\) by \(\epsilon_i\). The first reading is exactly \(\epsilon_i u_i\) before division. On a segment remove just the model increment. Concatenation transports the first error by the second model increment, then multiplies by the second error. The second BCH defect after division is \(O(|t-s|^{4/3})\) by the uniform two-thirds Hölder bound. Bisection sums this estimate, using the individual quadratic bound only at the finest scale. The same argument for the third reading now uses the second estimate on each half. See [the two estimates](QINilpotent/PaperI/VariationSegment/Third.lean).

Take pointwise limits along one ultrafilter. On appending a line of velocity \(v\), the equations in the free readings are
\[
  Y'(a)=-[a,[B_0v,u]],\qquad W'=-Y(B_0v)
\]
where \(B_0\) is the projected limiting model and the first equation differentiates with respect to the line parameter for fixed \(a\). The superlinear remainders disappear. These equations and the zero initial values give uniqueness on words. For \(u=A p_F\), use the exact linear family \(A_i+\epsilon_i A\) in place of the original motion. Uniqueness gives the same variation. On a word with endpoint the exponential of a pure Lie triple the third variation is therefore the ordinary three-term differential of that triple.

The varying linear projection onto the third reading is applied only after this argument. It converges on the free algebra by checking homogeneous triples. At equal endpoints the difference of the projected second variations is zero by the second path test. In the third equation the extra translation term is half this difference evaluated on the model first coordinate, so that the third path test also gives independence of the word. Apply the descended second reading to the chosen complement of the common kernel and use the full invertible block to identify directions. The two line equations become precisely those of the leading tensor. Continuity follows from the mean value estimate on short horizontal polygons, applied first to the second reading and then to the third. See [the assembled contradiction](QINilpotent/PaperI/BoxObstruction/Theorem.lean).

<a id="i-one-scalar-chord-for-detection"></a>

## Paper I §8, a shorter chord argument for th:detect

Only one non-zero scalar coordinate of the least-weight projection is needed. Fix an arbitrary direction \(v\) in the ordinary image. If \(S\) is the box dilation, every side has length at least \(R\), so \(RS^{-1}v\) and its half lie in a fixed compact set. Testing the same linear approximation on these two points suffices. This gives the bound for \(2g_v(R/2)-g_v(R)\) directly.

One may reduce the saving to \(\delta=\min(1,\theta\sigma,2\eta_0/3)\). Then
\[
 R^\delta\exp(-R^{2\eta_0/3}/p)\le p
\]
for \(R\ge1\), by \(s\le e^s\). The dependence on the moment order from this step is at most linear. The norm of the second difference controls the difference of the norms, which is all that summation from infinity requires.

To pass to an arbitrary ray above the stable space, take the lifted direction with the same ordinary first marking. The difference is ambient derived. For this scalar reading the action vanishes, so the error is an additive cocycle on the whole group. Apply the principal-letter comparison with one additional letter of square-root cost and then the intrinsic bounded-word estimate. See [the comparison](QINilpotent/PaperI/DetectRays/Derived.lean) and [the stable contradiction](QINilpotent/PaperI/DetectRays/Stable.lean).

<a id="i-close-the-symbol-system"></a>

## Paper I §9, closing the system in th:powers

The paragraph following the symbol test can be shortened. Choose a projection onto \(C(T)\) supported in the weight-one layer and impose that it vanishes on the chosen representative. This is homogeneous and commutes with the rescaling. Write the system as \(L v+\sum_\lambda r^{-\lambda}R_\lambda u\), where \(L\) is the limiting system, \(v=(u,z)\), and \(u\) consists of the horizontal readings. Every remaining coefficient has \(\lambda=\theta(2-t_I-t_J-s)>0\). There are only finitely many values.

Choose \(0<\delta\le\lambda\) for each of these values, taking any positive \(\delta\) if the sum is empty. The raw bound gives high squares for \(r^{-N\delta}u\) for some integer \(N\ge0\). If the estimate holds at \((k+1)\delta\), multiply the equations by \(r^{-k\delta}\). All the lower terms have high squares, so the fixed character test gives the estimate at \(k\delta\). This finishes by descent. No initial estimate for the central unknown or uniform inversion of a family of minors is required. See [Marks.close](QINilpotent/PaperI/PowerWeights/Closure.lean).

The continuation can also be made finite. For a common initial gain \(\gamma<1\) off \(V_1\) with \(0\le\gamma\), start at \(\theta_0=(1-\gamma)/2\). Then \((2+\gamma)(1+\theta_0/2)<3\). Use steps of size at most \(\epsilon=\theta_0/8\), shortening the last step. At the new parameter \(\phi\) the old ray bounds give costs \(1-\phi(1-s)+\epsilon\) for the readings of weight \(s\). The flag inequalities and \(4\epsilon<\phi\) leave a strict margin for each non-zero area and cubic term. Reach \(\phi=1\) including the endpoint squares. See [the fit of the old bounds](QINilpotent/PaperI/PowerContinuation/Fit.lean) and [the steps](QINilpotent/PaperI/PowerContinuation/Steps.lean).

<a id="paper-i-lift"></a>

<a id="i-intrinsic"></a>

## Paper I §§10–11, the class in le:loop and the list in pr:trace

Write \(c=n+2\) for the class of the inner algebra. Iterating the
adjoint action on \(Y\) puts the term with \(j\) adjoints in the
\((j+2)\)-nd term of its own lower central series. It is important here
to use the inner class to obtain the stated \(c/(c-1)\).
[The relative displacement estimate](QINilpotent/PaperI/AuditLoop/Relative.lean)
and [loop_inner](QINilpotent/PaperI/AuditLoop/Theorem.lean) give that
ratio, with the factor two in the commuting case. In the proof of
[the estimate on a derived flow](QINilpotent/PaperI/AuditLoop/Kappa.lean)
the strict inequalities are chosen before approximating either power
infimum. Neither infimum has to be attained.

There is a convenient convention for pr:trace. Allow a spanning list
instead of a basis, and retain the clock on the free group even when
its physical image is zero. At the end, for any of the rows in the
conclusion there is a stationary primitive \(p\) on the subgroup.
Pull it back along the homomorphism defined by the desired list. The
increment is then \(S_g p-p\), so the conclusion holds on that list,
including the one with the clock omitted. This is
[Result.all_lists](QINilpotent/PaperI/AuditTrace/Restriction.lean).

The estimates on endpoint cubics can also be shortened. Expand the
first slot alone in a basis adapted to the flag. Keep the bilinear
form in the other two slots intact and use its pair estimate. The
same list of inequalities then treats both endpoint cubics and
the defect of the second increment. See
[the first-slot expansion](QINilpotent/PaperI/TraceAdapt/Endpoint.lean)
and [the pair estimates](QINilpotent/PaperI/TraceCloser/Pairs.lean).

<a id="i-conjugate-before-differentiating"></a>

## Paper I §12, le:short, conjugate before differentiating

The following replacement for the paragraph beginning “Removing the
conditional area” shortens the proof of the derivative identity. It uses
the same powers and the same conditional expectation as the text. It
also explains why no choice of regularisation can affect the answer.

> Write \(\Omega_i(v,w)=T(i,v,w)\). For \(Y\in\mathfrak b\) take any
> sequence of approximate primitives \(p_r\), \(r=2^n\), with
> \(p_r=O_4(r^a)\) and \(\eta_Y-D_Yp_r=O_4(r^{a-1})\) on each row
> of cost \(a\). Put
> \[
>          A(i,Y)=\lim_r Q_B\Omega_i(p_r,\eta_Y).
> \]
> To see that the limit exists, subtract the expressions at adjacent
> scales. In the second slot replace \(\eta_Y\) by \(D_Yp_r\) and
> integrate by parts. The error and the resulting term are
> \(O_2(r^{a+b-1})\) on a pair of rows of costs \(a,b\). This is
> summable because \(a+b<1\). Comparing two choices at the same
> scale gives the same estimate, hence independence of the primitives.
>
> Fix \(g=\exp(tX)\), put \(Z=\operatorname{Ad}_gY\) and \(j=R_gi\).
> By the conjugation identity \(D_Z c(g)=R_gS_g\eta_Y-\eta_Z\).
> Therefore \(R_gS_gp_r-c(g)\) is an approximate primitive for \(Z\).
> Using this choice and moving one derivative off \(c(g)\) gives
> \[
>   S_g A(i,Y)= A(j,Z)
>        +Q_B\Omega_j(c(g),\eta_Z)
>        +Q_B\Omega_j(c(g),R_gS_g\eta_Y).
> \]
> Now differentiate at \(t=0\). Since \(c(1)=0\), continuity in
> \(L^4\) of each second argument suffices. The two last terms give
> \(2Q_B\Omega_i(\eta_X,\eta_Y)\), as required.

In particular the proof never differentiates a conjugation lifted to
the free group. See [independence of the limit](QINilpotent/PaperI/TransportCost/Windows.lean),
[finite covariance](QINilpotent/PaperI/TransportCocycle/Finite.lean),
[the product rule](QINilpotent/PaperI/TransportMotion/Fourth.lean)
and [conditional_area](QINilpotent/PaperI/TransportList/Theorem.lean).
The [weak curl identity](QINilpotent/PaperI/TransportCurl/Weak.lean)
uses invariance of the tests under the inner subgroup.

<a id="i-single-raising"></a>

## Paper I §12, find a fixed positive tensor one operator at a time

Among the non-zero positive semidefinite tensors \(Q\) annihilating the
passive forms, minimise the maximal length of a word in the infinitesimal
actions which is non-zero on \(\operatorname{im}Q\). This length is
finite by nilpotence of the action. If \(A=\bar\rho_X\) moves this image,
take \(k\ge1\) maximal with \(A^k\operatorname{im}Q\ne0\). The coefficient
of \(t^{2k}\) in \(\exp(tA)Q\exp(tA)^{\mathsf t}\) is
\[
  (k!)^{-2}A^k Q(A^k)^{\mathsf t}.
\]
It annihilates the same forms. Factoring \(Q\) as a sum of squares shows
that this coefficient is positive semidefinite, with image exactly
\(A^k\operatorname{im}Q\). Its maximal word length is at least \(k\)
smaller, a contradiction. Thus every action kills the original image.

See [the coefficient](QINilpotent/PaperI/TransportPositive/Highest.lean)
and [the descent](QINilpotent/PaperI/TransportPositive/Fixed.lean).

<a id="i-passive-eigen"></a>

## Paper I §12, read the diagonal action on the passive forms

In a simultaneous diagonal basis, orthonormal for \(B_d\), each
functional \(s\mapsto B_s(e_j,e_j)\) on \(S\) is non-zero since it
takes the value one at \(d\). Invariance gives
\[
 B_{\rho_X s}(e_j,e_j)
   =-2(\bar\rho_X)_{jj}\,B_s(e_j,e_j).
\]
Nilpotence of \(\rho_X|_S\) forces the eigenvalue to vanish.
Consequently \(B_{\rho_Xd}=0\), since all the passive forms are
diagonal. Invariance now makes \(\bar\rho_X\) skew-adjoint for the
positive definite form \(B_d\). Being nilpotent, it is zero.

See [the diagonal and skew-adjoint calculations](QINilpotent/PaperI/TransportMetric/Action.lean).

<a id="i-dual-rows"></a>

## Paper I §13, th:diag, read the dual rows before moving the section

In [the ordered system](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/hessian.tex#L90) the full
set of second derivatives can be convenient for exposition. Only a few
are used. Keep the \(L,L\) entries, the pure squares for letters over
\(R\), and \(YI,P_hI\) for \(I\) over \(L\). The first derivatives of
\(K_h\) are unchanged. These are precisely the
[rows used for the symbol](QINilpotent/PaperI/OrderedLocal/System.lean)
and the [final exclusion](QINilpotent/PaperI/OrderedLocal/Exclusion.lean).
The larger display in the draft is more symmetric.

Here is a short way to finish [th:diag](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/hessian.tex#L192)
once the terms with three distinct indices are gone.

> Keep the original lifts for a moment and put \(p_i=T(e_i,e_i,\cdot)\).
> Then \(p_i(s_j)=\delta_{ij}\), and on the section
> \[
>       T(e_i,e_j,e_k)=\delta_{ij}p_i(e_k)-\delta_{ik}p_i(e_j).
> \]
> Indeed only the repeated indices need checking. Skewness gives the
> formula there. With one of the last two entries in \(R\) the same
> identity follows from diagonality, and \(R=S\) kills the first slot.
> This proves \(T=\sum_i x_i\otimes(x_i\wedge p_i)\) on all of \(V\).
> In particular the \(p_i\) separate \(S/C\). To make them zero on the
> section take \(e'_j=e_j-\sum_i p_i(e_j)s_i\).

In the mixed case the identity means
\(T(e_i,v,w)=x_i(v)p_i(w)-x_i(w)p_i(v)\).
The [tensor computation](QINilpotent/PaperI/OrderedDiagonal/Tensor.lean)
and [change of lifts](QINilpotent/PaperI/OrderedDiagonal/Section.lean)
are independent steps. No second choice of the dual rows is necessary.

<a id="i-spanning-the-third-component"></a>

## Paper I §14, the last step of th:class

For fixed first lifts let \(B\) be the span of their brackets over \(E\). In pr:pair one may work with arbitrary extensions \(p\) of invariant third functionals. If \(p\) does not vanish on \(N_3\), choose \(z\in N_3\) with \(p(z)=1\) and replace the second section \(s\) by \(s-p(s)z\). This gives \(p\) itself as the reading on \(N_2\). Thus pr:pair says precisely that every linear functional vanishing on \(B+[\mathfrak h,N_3]\) kills \(N_3\). Separation gives
\[
  N_3\subset B+[\mathfrak h,N_3].
\]
Since \([\mathfrak h,B]\subset N_4\), iteration in the ambient lower central series gives \(N_3\subset B+N_4\). Fourth-component detection gives \([N,B]\subset N_5\), first for the chosen lifts and then for all elements of \(N\) by Jacobi. Consequently \(N_4=N_5=0\) by nilpotence. This also proves centrality. See [the section calculation](QINilpotent/PaperI/ClassPairs/Section.lean) and [the spanning argument](QINilpotent/PaperI/ClassPairs/Spanning.lean).

<a id="i-estimate-the-original-alternating-area"></a>

## Paper I §14, estimating the original alternating area

After correcting the first lifts to kill \(\tau(e_i,\cdot)\), one can dispense with the symplectic basis in the estimate of the alternating area. Put \(K=L(S)\), \(J_+=C\cap K^\perp\), \(J_-=C\), and use the full readings \(\tau(\cdot,j)\) for \(j\) in spanning lists of \(J_\pm\). Repetitions are harmless. The choice of the time direction follows by duality. Either \(S\cap C^\perp\) contains a vector with a non-zero passive coordinate, or \(-\sum p_i\) is represented by pairing with a vector of \(C\cap C^\perp\).

Let \(Q\) and \(B\) be projections with kernels \(C\cap J_+^\perp\) and \(C\cap C^\perp\), respectively. The visible readings and the corresponding auxiliary readings control every coordinate of each projection. Since \(K\subseteq J_+\), the first kernel is contained in \(J_+\) and is isotropic. Hence
\[
 \tau(x,y)=\tau(Qx,By)+\tau(Bx,Qy)-\tau(Qx,Qy)
           +\tau(x-Bx,y)-\tau(y-By,x).
\]
In the last two terms use
\(\tau(x-Bx,y)=\sum_i\tau(x-Bx,s_i)p_i(y)\).
The first three terms cost at most the sum of the two auxiliary prices. For the other two, a strict subquadratic price for \(\tau(x-Bx,s_i)\) suffices. The two orders of the area have the same estimate, including at the bottom height. This keeps \(M\) unchanged in this calculation. See [the projection identity](QINilpotent/PaperI/UpperForm/Hidden.lean), [the residual pair](QINilpotent/PaperI/UpperAxes/Radical.lean) and [the area estimate](QINilpotent/PaperI/UpperArea/Theorem.lean).

<a id="i-use-one-rational-list-at-two-heights"></a>

## Paper I §14, pr:pair, use the same rational list twice

The manuscript approximates the least feasible parameter from above.
There is a useful alternative. Separate the parameter in the lengths
from the height at which the equations are tested. This avoids
deciding which of the constraints becomes an equality.

> Let \(t_*\) be the smallest feasible parameter and \(B=2+t_*\).
> Choose \(\epsilon>0\) smaller than all the strict margins, and
> take a rational \(q\in[\max(0,t_*-\epsilon/2),t_*]\).
> In particular take \(q=0\) when \(t_*=0\).
> Use \(q\) in the two auxiliary lengths throughout. First test at
> \(B+\epsilon\). The return estimate for each supported row gives
> \(4r(u_i,Y)<t_*-\epsilon\), where \(r(u_i,Y)\) is the infimum
> of the physical powers on the clock. Thus we can test the very same
> list at \(B-\epsilon\), unless \(t_*\) is the lower endpoint.
> The new row estimates imply feasibility at \(t_*-\epsilon/2\),
> since this parameter does not exceed \(q\). At the lower endpoint
> test at \(B\) itself. The strict endpoint inequality is then
> impossible.

The [minimum argument](QINilpotent/PaperI/UpperLengths/Minimum.lean)
is over real parameters. The [strict margins](QINilpotent/PaperI/UpperTrial/Room.lean)
and [two applications](QINilpotent/PaperI/UpperTrial/Theorem.lean) do not
require attainment of a single flow power infimum.
[Returned.reduce](QINilpotent/PaperI/UpperTrial/Return.lean) checks both
auxiliary lengths when passing back to the real parameters.

In case (ii) let \(d\) be the trial height and let \(\bar u\) be the
strict upper bound for the costs of all the \(u_i\) in
[the trial](QINilpotent/PaperI/UpperTrial/Setting.lean).
When \(2+\bar u<d\) the [ordinary estimate](QINilpotent/PaperI/UpperHeat/Theorem.lean)
suffices. Otherwise take a strict upper bound \(v<1\) for the passive
first rows in the list, with \(v+(3+v)/2<d\).
The preliminary drift estimate uses \(s=(3+v)/2\), so
\(1+v<s<2\). The [raised trial](QINilpotent/PaperI/UpperPreliminary/Raise.lean)
keeps the lengths fixed. [The slope estimate](QINilpotent/PaperI/UpperPreliminary/Theorem.lean)
gives coefficients invariant under the entire list action. In the
change-of-base formula the linear drift has to be subtracted on the
[right interval](QINilpotent/PaperI/UpperCorrection/Difference.lean).
For [the corrected integral](QINilpotent/PaperI/UpperCorrection/Estimate.lean)
use stationary replacement at \(d=2\). For \(d>2\), an ordinary line
estimate at a height strictly between \(\max(2,v+s)\) and \(d\)
already suffices.

<a id="i-rank"></a>

## Paper I §15, th:common, one extra row in the rank test

Here is a version of [the character argument](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/kernel.tex#L69)
which avoids continuity of the family of kernels. Use an equal-length
list whose markings span \(F_0\). Redundant letters over the \(s_j\) and
the specified \(d\) can be included from the start. Let \(P\) send a
formal linear combination of letters to its marking and let
\(B_q(v)=T_q(v,\cdot,\cdot)\).

> Suppose that a non-zero complex character \(\chi\) and a non-zero
> \(m\in Z\otimes\mathbb C\) solve the symbol equations. Since the
> \(P^{-1}S_q\) span the letter space, \(\chi\) does not vanish on
> one of them. At this \(q\) adjoining \(\chi\) to \(B_qP\) strictly
> increases the rank. Here we may take the real and imaginary parts as
> two real rows. The rank of \(B_qP\) is constant on \(\mathcal O\),
> since \(P\) maps onto \(F_0\) and \(S_q\subset F_0\) has constant
> dimension. Thus a non-zero minor gives the same strict increase
> throughout a neighbourhood of \(q\). Choose \(q'\) there with
> \(q'(m)\ne0\). The symbol equations force \(\chi\) to vanish on
> \(P^{-1}S_{q'}\), a contradiction.

One may equally well use a single real component of \(\chi\) which is
non-zero on the first kernel in question. The [rank estimate](QINilpotent/PaperI/KernelRank/Open.lean)
and [passage to preimages](QINilpotent/PaperI/KernelRank/Sum.lean)
work along a real pencil. The [list construction](QINilpotent/PaperI/KernelPhysical/Theorem.lean)
requires no compatibility between the diagonal frames of different
measurements.

<a id="i-an-affine-estimate-at-the-critical-area"></a>

## Paper I §16, the critical area estimate in th:third

In [the argument for eq:criticalarea](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/third_endpoint.tex#L40)
the normalising lengths are \(l=r^a\), \(R=r^h\), \(t=R^2\), with \(h=a-1\).
There is a way to use the affine estimate of §4 directly. It avoids an
extra integration parameter in the last flow increment.

> First send the horizontal letter to zero, retaining the letter \(Z'\)
> of length \(R^2\). The horizontal window is now zero. For the other
> letter use the doubled window at \(\lfloor hn\rfloor\). These indices
> are distinct and the change in scale is bounded. The affine estimate
> on a compact box bounds the normalised vertical restriction by the
> sum of a square family and the translate of a square family along
> \(Z'\). Restore the horizontal translation in \(\Delta/R\). The two
> terms are now translated by \(Y\) and by the pair \((Y,Z')\),
> respectively. Positive transfer on these two lists proves the
> asserted square estimate. Differentiating against the test gives
> the estimate for \(D_2F/R\).

See [the vertical restriction](QINilpotent/PaperI/AreaPlane/Single.lean)
and [its translation](QINilpotent/PaperI/AreaPlane/Vertical.lean).

The weak product identity can also be proved directly with one derivative
on each factor. For a test \(\varphi\) and two scalar rows \(u,v\) of
the primitive, consider the integral of
\(\varphi(g)u(g)(D_2v)(g\exp(sY))\). Absorb the horizontal length into
\(Y\). Moving the translation onto \(\varphi u\) gives one expression
for the derivative at zero. Integrating by parts in \(D_2\) first,
using commutation of the two translations on \(v\), gives another.
Equality of the two expressions gives
\[
 \int u(D_1v\,D_2\varphi-D_2v\,D_1\varphi)
 =\int \varphi(D_1u\,D_2v-D_2u\,D_1v).
\]
The translated integrals have a common compact support for bounded
\(s\), and the derivatives are continuous in the finite moments used
in the products. This justifies differentiation. Splitting off the
horizontal restriction and contracting with \(\tau\) yields the
identity in the manuscript, with its factor two.

See [the two differentiations](QINilpotent/PaperI/AreaCommute/Wedge.lean),
[the horizontal restriction](QINilpotent/PaperI/AreaCommute/Split.lean),
[the scale factors](QINilpotent/PaperI/AreaCritical/Balance.lean) and
[the resulting estimate](QINilpotent/PaperI/AreaCurl/Physical.lean).

<a id="i-weighted-symbol"></a>

## Paper I §16, eq:thirdX, closing the weighted system

In [the last row](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/third_endpoint.tex#L239)
the letters \(X,Y,E'\) have formal degrees \(1,k+1,1\). The argument
with minors in [§9](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/powers.tex#L213) uses degree
one for every letter. A suffix of a prescribed degree \(N\) need no
longer exist. If retaining the reference, use a minor in each degree
from \(N\) through \(N+k\). Reading the word from the right, stop as
soon as the weight reaches or exceeds \(N\). The suffix then has one of
these degrees.

A short alternative is to replace the paragraph beginning “The
coefficients have limits” by the following descent.

> At \(b=3\) the coefficients are constant, so the character criterion
> applies directly. For \(b<3\) put \(\delta=3-b\). Suppose
> \(r^{-(t+\delta)}u_n/r\) has high squares, where \(t\ge0\).
> Multiply the relation by \(r^{-t}\). Every mixed term has the
> additional factor \(r^{-\delta}\), so transposition gives high
> squares for it. We now have the estimate for pure powers of all
> three letters acting on \(r^{-t}u_n/r\), hence for this last
> expression itself. Start at a sufficiently large multiple of
> \(\delta\) using the raw box bound and descend to zero.

See [the constant system](QINilpotent/PaperI/ExteriorSymbol/Equal.lean)
and [the descent](QINilpotent/PaperI/ExteriorSymbol/Theorem.lean).
The middle row already has pure powers. The conclusion of the theorem
is unchanged.

<a id="i-calculate-the-correction-directly"></a>

## Paper I §17, a shorter calculation of the correction

This is an optional simplification of the argument following eq:cutK2.
Write \(v_j=d_A a_j\). The derivative identity preceding the cancellation
of \(B_j\) is unchanged. Every row of \(v_j\) lies on the cut, so
orthogonality replaces \(\xi\) in \(\mathbb E[v_j\wedge\xi]\) by
\(P_j\xi\). Moreover \(P_j\xi-v_j\) takes values in \(J\), since both
forms have first component \(P_j\eta\). As \(J\) is abelian,
\[
  \mathbb E\big([v_j\wedge\xi]-Q(v_j)\big)
    =\mathbb E\big(Q(P_j\xi)-Q(P_j\xi-v_j)\big)
    =\mathbb E Q(P_j\xi).
\]
Thus \(d_{J,0}K_j=\mathbb E Q(P_j\xi)-\Omega_j\) holds exactly on
each cut. Strong convergence now gives eq:cuteq directly. This avoids
expanding \(B_j\) and treats all components of the fluctuation together.
See [der_cut](QINilpotent/PaperI/LiftGraph/Orthogonal.lean) and
[MC.cuteq](QINilpotent/PaperI/LiftCut/Exact.lean).

<a id="i-cycle-cancellation-without-a-long-letter"></a>

## Paper I §17, le:cycle at the endpoint

There is a variant of the first half of the proof which dispenses with the
long letter. It uses the summability in th:third. Keep the cycle identity
eq:cycleibp and the two limits in the manuscript.

Here is a common kernel for all radii. Consider the functions of \(r\)
of the form \(v(r)=\operatorname{Ad}(p(r))(rX)\), where \(p\) ranges over
finite words in \(\exp(rX_j)\). Their span is finite dimensional. In fact
each is a polynomial whose coefficient of \(r^j\) belongs to the \(j\)-th
lower central term, as follows by expanding the adjoint one letter at a
time. Take a basis \(v_i\) from this family and put
\[
  g_r(z)=\prod_i\exp(z_i v_i(r)).
\]
Increasing \(z_i\) by \(t\) multiplies \(g_r(z)\) on the left by
\(\exp(t c_i(z,r))\), where \(c_i\) is \(v_i\) acted on by the preceding
factors. For fixed \(z\) these factors are again words in the same sense,
by conjugation. Thus \(c_i(z,\cdot)\) has coordinates in the chosen basis.
These coordinates are polynomial in \(z\) and their matrix is the identity
at zero. Choose a smooth density \(\phi\) of mass one with compact support
in the invertibility neighbourhood. For each \(X\) there is a smooth vector
field \(k_X\) supported there with
\[
  \sum_i k_X^i(z)c_i(z,r)=\phi(z)\,r X
\]
simultaneously for all \(r\). Apply the inverse matrix to the coordinates
of \(r\mapsto rX\) and multiply by \(\phi\).

Set \(u_r=-\int\phi(z) U(g_r(z))\,dz\). The cocycle identity and integration
by parts give
\[
  D_X u_r=\alpha_X+r^{-1}\int \operatorname{div}k_X(z)\,U(g_r(z))\,dz.
\]
To justify this in \(L^4\), first pair in \(L^2\) with smooth test vectors.
The derivative along the \(i\)-th coordinate of the paired increment is
\(\langle\alpha_{c_i},y\rangle-\langle U(g_r(z)),D_{c_i}y\rangle\).
Integrate the resulting weak identity against translates of the test
vector. Separation gives the integral identity for the orbit in \(L^2\).
Both sides lift to \(L^4\), where the continuous integrand gives the
strong derivative.

On the support of the kernel all these words have length \(O(r)\) for
positive integral \(r\). Use \(r=8^n\) and th:third with \(p=2,4\). On any
fixed finite list of directions, including \(Y\), there are
\(A\in\ell^2\), \(B\in\ell^4\) with
\[
 \|u_r\|_p\le 2^n C_{p,n},\qquad
 \|(\alpha-du_r)_X\|_p\le 2^{-2n} C_{p,n},\qquad
 C_{2,n}=A_n,\quad C_{4,n}=B_n .
\]
An enlargement of the word ball by a fixed factor just shifts the
dyadic index. In the estimate on a cut difference at neighbouring scales
use \(A'_n=A_n+2 A_{n+1}\) and \(B_n\), taking \(u_{8^n}\) in eq:cycleibp.
The bound is a constant times
\(2^{-n}A'_n B_n + A'_n B_n^2\), a summable sequence. For a fixed cut
one adds \(O_j(2^{-n})\) to \(A_n\). The diagonal identity is estimated
in the same way. This proves the claimed cancellation.

See [the frame](QINilpotent/PaperI/SmoothWord/Frame.lean),
[the kernel identity](QINilpotent/PaperI/SmoothWord/Weights.lean),
[the weak derivative](QINilpotent/PaperI/SmoothOrbit/Physical.lean),
[the simultaneous estimates](QINilpotent/PaperI/SmoothOrbit/Window.lean)
and [le_cycle](QINilpotent/PaperI/SmoothCycle/Cycle.lean).

<a id="paper-i-choices"></a>

<a id="i-smoothing"></a>

## Paper I §18, th:moving and the choice of smoothing

The [smoothing in Lean](QINilpotent/PaperI/HullPatch/Products.lean) uses local
interpolation on a net. The draft uses centres of mass. For the conditional
conclusion of th:moving, it is useful to record why the choice has no effect.
This argument also avoids having to compare parametrisations of the two
compact hulls.

> Use the same averaging density and pass to a common subsequence along
> which both laws converge. Write \(p\) for the first logarithmic projection
> on the target. For a rebased map \(b\), a first-layer vector \(X\) and a
> vector \(y\) in the target first layer, test the law by
> \[
>      b\longmapsto
>      \left\|2^{-j} p\bigl(b(\exp(2^jX))\bigr)-y\right\|.
> \]
> For fixed \(j\) this is continuous. Compare the smoothings at the same
> base. Before rebasing their values at either endpoint differ by a
> uniformly bounded amount. The first projection is additive. Thus
> the two tests differ by \(O(2^{-j})\), uniformly in the base. Average
> over the bases and pass to the weak limits with \(j\) fixed. The same
> bound holds for the difference between the two integrals. Now let
> \(j\) tend to infinity. On almost every ergodic component the mean
> of this test tends to \(\|AX-y\|\),
> where \(A\) is the component marking, by le:scaling. The quotient by
> \(2^j\) is an average of unit increments, uniformly bounded on the
> compact hull. We may therefore take the limit under the integral over
> components. The two laws give the same answer. For a proposed common
> restriction \(U\), take a basis of \(C_{\mathfrak g}\) and put \(y=UX\)
> on each basis vector. The resulting finitely many integrals vanish
> precisely when the restriction is \(U\) almost surely.

The sequence defining either prescribed law can be retained when taking
a further subsequence for the other. See [the comparison at finite length](QINilpotent/PaperI/MovingChange/Compare.lean),
[the limit](QINilpotent/PaperI/MovingChange/Limit.lean),
[the equivalence](QINilpotent/PaperI/MovingChange/Agreement.lean) and
[the prescribed full lift](QINilpotent/PaperI/MovingChange/Manifold.lean).
The comparison itself is independent of the heat hypothesis.

<a id="i-lift-law"></a>

## Paper I §18, lift a prescribed density to the free group

The [discrete argument](#i-discrete-radii-for-the-ordered-moments)
can be used with the density in the statement. In scaled logarithmic
coordinates the free projection \(p_R\) tends to a surjective linear
map \(p\). Choose \(s\) with \(ps=I\). Lift \(\chi\) through \(p\)
by multiplying by a smooth probability bump on \(\ker p\) in the
coordinates \(sx+z\), with the constant Jacobian included. Now
\[
 p_R=p\big(I+s(p_R-p)\big).
\]
The endomorphism in parentheses tends to the identity. Its pushforward
of the fixed lifted density differs from that density by \(o(1)\) in
\(L^1\), by the change of variables formula on a common compact set.
Thus the error is small even when the bounded test functions vary
arbitrarily with \(R\).

See [the projection](QINilpotent/PaperI/AuditMoving/Projection.lean),
[the factorisation](QINilpotent/PaperI/AuditMoving/Linear.lean),
[variation](QINilpotent/PaperI/AuditMoving/Variation.lean) and
[the lifted density](QINilpotent/PaperI/AuditMoving/Density.lean).

<a id="i-resolve-law"></a>

## Paper I §18, decompose the specified invariant law

For the statement in §18 the choice of a single ergodic law in
[§2](#i-hull-law) would be insufficient. Here is a compactness proof
of the precise decomposition needed.

On the compact metrisable space of invariant laws, consider probabilities
with barycentre \(\mu\). For each continuous real \(f\) on the hull
take the second moment of \(\lambda\mapsto\int f\,d\lambda\).
Order the resulting lists of moments coordinatewise and take a maximal
list. It exists since the image is compact and every chain has an
upper bound by the finite intersection property.

If an invariant law splits as the midpoint of two others, replace it
by equal masses at these two laws. For a measurable choice of such
splittings the barycentre is unchanged and each second moment increases
by one quarter of the mean square gap in the corresponding integrals.
For each \(n\ge1\) select a split at distance at least \(1/n\) wherever
possible, taking the trivial split elsewhere. The graph of the constrained
choice is compact. A sequence of finite closed covers of the space of
pairs, of mesh tending to zero, gives a Borel choice by retaining the
first piece at each stage whose intersection with the preceding choices
still meets the fibre. The tests of non-emptiness here are projections
of compact sets. Maximality and a countable separating family now give
equality of the two laws almost surely. Thus the representing probability
is carried by extreme laws, which are ergodic.

See [the selection](QINilpotent/PaperI/MovingChoice/Limit.lean),
[maximality](QINilpotent/PaperI/MovingChoice/Maximal.lean),
[extremality](QINilpotent/PaperI/MovingChoice/Extreme.lean) and
[the decomposition](QINilpotent/PaperI/MovingChoice/Theorem.lean).

<a id="i-moving-contract"></a>

## Paper I §18, contract the whole fibre at once

Fix \(i<j\). Let \(c\) be the free class and \(E\) the retraction
killing \(X_j\). After subtracting the character, take \(0<\nu<1\)
as in the fixed-flag estimate and put \(t=r^{\nu/(c+1)}\).
For \(y\) in the given compact set let \(h=(Ey)^{-1}y\). In
\(\delta_r h\) multiply all letters by \(t/r\) and \(X_j\) by the
additional factor \(t^{-c}\). The result remains in a fixed compact
set. Indeed each monomial in \(\log h\) of total length \(a\) has
\(b\ge1\) copies of \(X_j\) and carries the factor \(t^{a-cb}\).

Express this point by a bounded word and undo the change of scale.
Ordinary letters cost \(O(r/t)\) and the exceptional letter costs
\(O((1+rt^{c-1})^{1-\nu})=O(r/t)\). In the twice differentiated
kernel the term with \(Ey\) vanishes by invariance under the killed
letter, just as in the draft. The gain is \(\nu/(c+1)\).

See [the word](QINilpotent/PaperI/MovingFibre/Expander.lean),
[the exponents](QINilpotent/PaperI/MovingFibre/Power.lean),
[oscillation](QINilpotent/PaperI/MovingFibre/Oscillation.lean)
and [cancellation](QINilpotent/PaperI/MovingSmooth/Gain.lean).

<a id="i-discrete-radii-for-the-ordered-moments"></a>

## Paper I §18, le:ordered and the choice of radii

Here is a discrete replacement for the interpolation in
[eq:movingtail](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/moving.tex#L252).
It suffices for the two limits in le:ordered. Work first with a smooth
compact probability density on the free group. The passage from an
arbitrary prescribed density on the source is justified by
[transfer through the free model](QINilpotent/PaperI/AuditMoving/Physical.lean).
For the gain in a mixed derivative one may subtract the appropriate
character separately for that derivative. Its mixed derivative is zero.
Thus the ordered product can use the original functions throughout.

> Index the \(m\) factors from \(0\) to \(m-1\). Write \(\kappa>0\)
> for the gain in eq:orderedder and choose an integer \(d\ge m\)
> with \(d\kappa\ge m\) and \(d>0\). For \(2^{2dk}\le R\) compare
> the two lists of radii
> \[
>          q_i^-(k)=2^{(d+i)k},\qquad
>          q_i^+(k)=R\,2^{-(d-i)k}.
> \]
> Each list has the form \(q_i=A t^i\), with \(t=2^k\),
> \(t^d\le A\) and \(At^d\le R\). Increasing the radii by bounded
> factors costs \(O(t^{-1})\) in the averaged product. Indeed, change
> one factor at a time and integrate its derivative by parts. The
> difference of the two primitives costs \(O(q_i)\). When the derivative
> falls on the density, an earlier factor or a later factor, the
> respective costs, up to fixed constants, are
> \[
>       q_i/R,\qquad q_i/q_j^{1+\kappa}\quad(j<i),\qquad
>       q_i/q_j\quad(i<j).
> \]
> Each is at most \(t^{-1}\). For the middle inequality use
> \(t^m\le A^\kappa\). Move up the lower list and down the upper list
> to the largest \(k\) with \(2^{2dk}\le R\). There the two lists differ
> by a factor at most \(2^{2d}\). Summing the two geometric tails and
> the intervening step costs \(O(2^{-k_0})\) from any starting index
> \(k_0\). For fixed \(k_0\) the lower radii are fixed and the upper
> radii are fixed multiples of \(R\). Take the limit in \(R\) and
> then send \(k_0\) to infinity.

See [the change of a single factor](QINilpotent/PaperI/MovingProduct/Step.lean),
[the inequalities](QINilpotent/PaperI/MovingScales/Profile.lean),
[the sum](QINilpotent/PaperI/MovingScales/Span.lean) and
[the two limits](QINilpotent/PaperI/MovingScales/Theorem.lean).

<a id="i-real-logarithms"></a>

## Paper I §18, eq:movinglog

The logarithm can be handled entirely over the reals. Write \(S\) for the
semisimple part of \(H\). On bilinear maps consider precomposition by \(H\)
in either input and postcomposition by \(H\) in the output. These three
operators commute. The product of the first two minus the third annihilates
the bracket. Its semisimple part is obtained by replacing \(H\) by \(S\)
throughout, and still annihilates the bracket. Thus \(S\) preserves the
bracket. On a quotient on which \(H\) is unipotent, \(S\) induces the
identity. For \(H_u=S^{-1}H=1+N\) the polynomial
\[
                        \sum_{j\ge0}\binom tj N^j
\]
preserves the bracket at every non-negative integer, hence identically.
Differentiate at zero to obtain the lifting derivation. This is an
alternative to the complex eigenspace proof in the text.

See [the three commuting actions](QINilpotent/PaperI/MovingJordan/Bilinear.lean),
[the unipotent lift](QINilpotent/PaperI/MovingJordan/Theorem.lean),
[polynomial interpolation](QINilpotent/PaperI/MovingFlow/Time.lean) and
[the averaging step](QINilpotent/PaperI/MovingFlow/Average.lean).

<a id="i-central-correction-with-the-same-support"></a>

## Paper I §19, the central correction in sec:mix

For [the Engel example](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/examples.tex#L8) one can make
the central correction vanish off the same annuli as the twist. Here are
explicit choices.

> Take a smooth cut-off \(\beta\) supported in \([2,6]\) and identically
> one on \([3,5]\). Put \(\chi(s)=s\beta(s)\). On the annulus
> \(1<|v|^2/R^2<9\), with \(R=4^n\) and \(s=|v|^2/R^2\), use angle
> \(\pi\chi'(s)\) and central displacement
> \[
>                \tfrac{\pi R^2}{2}\bigl(s\chi'(s)-\chi(s)\bigr).
> \]
> Both functions vanish near the two edges. The differential of the
> second is \(\tfrac12|v|^2\) times the differential of the first.
> The central component of the differential in left frames is therefore
> unchanged. On the inner plateau the angle is \(\pi\) and the displacement
> is zero. Outside the disjoint annuli take the identity.

The annuli are [locally finite](QINilpotent/PaperI/ExampleTwist/Bands.lean).
The [profile](QINilpotent/PaperI/ExampleTwist/Profile.lean),
[contact calculation](QINilpotent/PaperI/ExampleEngel/Twist.lean) and
[limiting maps](QINilpotent/PaperI/ExampleEngel/Hull.lean) give the
two fixed points used in the draft.

<a id="i-one-generating-function-for-both-contact-maps"></a>

## Paper I §§19–20, one construction of the contact maps

The [strip calculation](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/examples.tex#L77) and
[the periodic construction](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/rigidity/threshold.tex#L108)
need only the first variation and uniform bounds on the remainders.
The following generating function works for both, in the coordinates
of §20, where the contact form is \(dz+y\,dx\).

> In a unit strip write \(\xi=\xi_0+\alpha x+\beta z\) and let
> \(H(\xi,q)\) be periodic in \(\xi\), supported away from the edges
> in \(q\). Solve
> \[
>       q=y+t(\beta y-\alpha)H_\xi(\xi,q)
> \]
> and put \(u=tH_q(\xi,q)\). Right multiply the point by the displacement
> \[
>                  (u,q-y,tH(\xi,q)-u(q-y)).
> \]
> Thus the image in ordinary coordinates is
> \((x+u,q,z+tH(\xi,q)-qu)\). Its contact form pulls back to
> \((1+t\beta H_\xi)(dz+y\,dx)\). For sufficiently small \(|t|\)
> the equation is a uniform contraction in \(q\). The map is the identity
> near each edge, and its horizontal first variation is
> \((H_q,(\beta y-\alpha)H_\xi)\) at \(q=y\).

Take \((\alpha,\beta)=(1,0)\) for the strips and \((0,2\pi)\) for the
central oscillation in a fundamental domain. The [implicit equation](QINilpotent/PaperI/ExampleContact/Recipe.lean),
[displacement](QINilpotent/PaperI/ExampleContact/Field.lean),
[contact identity](QINilpotent/PaperI/ExampleContact/Derivative.lean)
and [global inverse](QINilpotent/PaperI/ExampleContact/Equiv.lean)
are proved directly. This change keeps the cubic coefficient in eq:packets
and the quadratic coefficient in eq:heisstep.

<a id="i-a-direct-bound-on-the-strips"></a>

## Paper I §19, the strip estimate in sec:cutexample

For the conclusions about the two families of cuts one can bypass the
full sequence of bounds in eq:packets. On a given strip use the identity
with the Jacobian for the actual displacement. In this expression the
velocity contributes one power of \(t\), and the Jacobian two. The
[linear term](QINilpotent/PaperI/ExampleStrips/Leading.lean) has only
two harmonics. Its cubic contribution is zero if both or neither
are retained. If only the second is retained the coefficient is the
[negative Dirichlet integral](QINilpotent/PaperI/ExampleWaves/Constant.lean).

After including the probability of the strip, the error on a strip of
width \(R\) is at most
\[
           C t^4 \min\{\sqrt R,2j/\sqrt R\}
\]
for the standard cut at \(1/j\). For the second bound move one derivative
onto a cut primitive and use the inverse bound \(j\). On sufficiently
narrow strips the actual contribution vanishes identically since the
whole non-constant part is retained. The [difference estimate](QINilpotent/PaperI/ExampleStrips/Difference.lean),
[weights](QINilpotent/PaperI/ExampleStrips/Weighted.lean) and
[active window](QINilpotent/PaperI/ExampleStrips/Window.lean) now give
the required sum over the widths. The estimate concerns the summed cuts.
One can omit a separate assertion of rapid decay in the mode number if
adopting this proof.

<a id="i-strip-law"></a>

## Paper I §19, obtain the strip law from two compact rotations

The calculation uses the conditional law in one strip and the reflection
of all phases. Independent random phases in distinct strips are optional.
Here is the construction in the formal proof.

Suspend an irrational rotation of the circle with roof \(R_k\) on
intervals of lengths proportional to \(R_k^{-3/2}\). The roof is
integrable and its lower bound is positive. Take the product with Haar
probability on the closure of the line
\[
  t\longmapsto (t/R_k\bmod 2\pi)_k .
\]
In each strip of type \(k\) use the phase \(\pi/2+z_k\) for the
same point \(z\) of this compact group. The proportion of space
occupied by strips of type \(k\) is proportional to \(R_k^{-1/2}\).
Conditional on this type, the relative height and phase are independent
and uniform, since the coordinate homomorphism is onto.

Vertical translation is ergodic on the suspension factor. Horizontal
translation on the second factor is ergodic by density of the line.
Together they give an ergodic plane action. With this choice the claim
of ergodicity in the draft must refer to the **joint** action on the
product. Inversion \(z\mapsto-z\) implements
\(\varphi\mapsto\pi-\varphi\) simultaneously in all strips.

See [the roof](QINilpotent/PaperI/ThresholdStrips/Stack.lean),
[the compact group](QINilpotent/PaperI/ThresholdStrips/Phase.lean),
[the marginal and reflection](QINilpotent/PaperI/ThresholdStrips/Marginal.lean),
[joint ergodicity](QINilpotent/PaperI/ThresholdStrips/Joint.lean)
and [the resulting law](QINilpotent/PaperI/ThresholdStrips/Theorem.lean).

<a id="i-detect-rows-without-primitives"></a>

## Paper I §§19–20, detecting the absence of primitive rows

Here is a short way of seeing the assertion about the least ideal in
the two planar examples, once the cuts have been computed.

> If a non-zero row of the horizontal error has a square integrable
> primitive \(u\), complete the row to a basis of the dual plane.
> The area form in these coordinates is a non-zero multiple of the
> standard determinant. In the first row the cut primitive equals
> \(P_j u\), by uniqueness. By integration by parts the two terms
> of the area pairing are equal after taking account of the sign.
> The resulting scalar product pairs \(P_j u\) with the other row
> of the fixed velocity. Its limit is independent of the cuts by
> strong convergence. Thus any disagreement between cut limits, or
> failure of convergence, excludes every non-zero primitive row.

This is [the primitive test](QINilpotent/PaperI/ThresholdContact/Primitive.lean).
It applies both to the two distinct limiting values in §19 and to the
arbitrary subsequential shears in §20.

<a id="i-geometric-scales-and-half-period-cancellation"></a>

## Paper I §20, the cross terms in eq:heisseries

In the converse of th:threshold one can take \(R_k=4^k\). An
[ergodic joining](QINilpotent/PaperI/ExampleLattice/Motion.lean) with Haar
marginals suffices. For this choice of scales the calculation of the
off-diagonal terms changes. In particular orthogonality of successive
coordinate differences under a product measure should be replaced by
the following estimate.

> Translate centrally by \(R_k^2/2\). This fixes every earlier
> coordinate, since \(R_k^2/(2R_i^2)\) is an integer for \(i<k\).
> It reverses the sign of the first variation in coordinate \(k\),
> even at its translated argument, since the argument depends on
> the earlier coordinates. The cut commutes with the translation.
> Thus only the even part of the new derivative pairs with the old
> sum. Its norm is \(O(t_k^2)\) and the old sum is \(O(\sqrt{R_k})\).
> The resulting error is \(O(t_k)\), uniformly in the cut. For the
> opposite cross term first move the derivative by parts.

The series of these errors is summable. The diagonal comparison uses
only the individual Haar marginals. The [half-period](QINilpotent/PaperI/ExampleCascade/Halves.lean),
[cancellation](QINilpotent/PaperI/ExamplePacket/Cross.lean) and
[sum of remainders](QINilpotent/PaperI/ExamplePacket/Remainder.lean)
therefore give a fixed limiting correction to the same planar walk.
This supplies an alternative to the transcendental parameter in the text.

<a id="i-kernel-pair"></a>

## Paper I §21, estimate the pairing on the entire preimage of the kernel

The last basis argument in le:rowkernel also bounds the power infimum
of \(v_i\) by \(2/3\) on \(D_{\ker x_i}\). Use that bound on the
simultaneous kernel of \(x_i,p_i\) and on one lift of \(s_i\). Together
they give a basis of the required preimage. On the same subgroup the
power infimum of \(u_i\) is at most \(1/5\) by eq:finalinner. Thus
\(1/4\) and \(7/10\) are available in le:pairing, and their sum is
less than one. This proves existence of the common limit in one step.

See [extension of the power estimate](QINilpotent/PaperI/AmbiguityPair/Kernel.lean)
and [the pairing](QINilpotent/PaperI/AmbiguityPair/Common.lean).
The decomposition of \(Y\) in the draft gives the same conclusion.

<a id="i-choose-cuts-on-the-dual-space"></a>

## Paper I §21, th:allchoices

One can work throughout on the space of tests \(\mathcal Y^*\), without a fixed identification with \(\mathcal Y\). Start with all tests. If the current subspace \(U\) is not contained in \(\mathcal C\), select a test there outside \(\mathcal C\). Take finite sums of projections successively farther out on which the absolute value of this test tends to infinity. The restrictions of the corresponding evaluations to \(U\) then have norms tending to infinity. Pass to a subsequence on which the normalised restrictions converge to a unit covector. The absolute readings tend to infinity for every vector outside its kernel. Repeat on the kernel. Dimension decreases at every step. This gives a finite list of sequences witnessing divergence of every test outside \(\mathcal C\). Interleave them as in the text.

For the last algebraic step use the map \((u,\ell)\mapsto u+(\ell F(P_j))_j\) on convergent sequences times the test space. The desired functional \(\lim u+\ell(y-C_0)\) kills its kernel by the description of convergent tests. Hence it factors through the image and extends linearly. This avoids a further basis choice.

The proof of absolute convergence and local additivity needs only that below each fixed cut the scalar readings are finite sums of matrix coefficients of the projection. Uniqueness of primitives gives this property. It also covers the full cochain because the derivative of the lifted primitive is a sum of projected fields. The central correction uses a fixed right inverse throughout.

<a id="paper-ii-start"></a>

<a id="ii-the-free-example-and-the-engel-shear"></a>

## Paper II §1, the Engel example and the free example

A direct construction makes the Engel example independent of the rigidity literature. In the Engel algebra with \([X,Y]=Z,\ [X,Z]=W\), send \(X\) to \(X+Y\) and fix \(Y,Z,W\). The induced graded automorphism fixes the subgroup \(x=0\) pointwise and preserves the coordinate \(x\). Use it on \(x>0\) and use the identity elsewhere. Across the interface, translate one endpoint onto the subgroup along \(X\). The length of that displacement is bounded by a constant times the distance between the two endpoints, since their first coordinates have opposite signs. The triangle inequality gives the upper estimate, and the same proof with \(X-Y\) gives the inverse estimate. Agreement with the identity on the negative half-space precludes affinity. See [the Engel, free and product examples](QINilpotent/PaperII/AuditExamples/Theorem.lean). This is an optional replacement of a citation in a motivating example.

<a id="ii-which-reductions-can-be-read-separately"></a>

## Paper II §2, proof details and optional revisions

These notes concern the checked implications only. They leave the
statements unchanged. No edits have been made to the manuscripts.

<a id="ii-integration"></a>

### Integrating along generator lines in red:normal

The manuscript compresses the integration step to a sentence. A direct
argument with distance to a subgroup needs care, since right multiplication
by an element of the subgroup need not preserve that distance. The following
insertion makes the step explicit.

> Here is the integration argument. Let \(c\) be the image of a typical
> generator line and put \(H=H_E\). Almost everywhere in \(t\), the point
> \(c(t+h)\) lies within \(o(|h|)\) of \(c(t)H\). We descend the tower
> \(H\leq N(H)\leq N(N(H))\leq\cdots\), which reaches the whole group by
> nilpotence. Suppose that all increments of \(c\) lie in \(N(J)\), where
> \(J\) is a term of the tower. Fix \(s\) and set \(u(t)=c(s)^{-1}c(t)\).
> Since \(u(t)\) normalises \(J\), the function \(d(\,\cdot\,,J)\) is
> constant on \(u(t)J=Ju(t)\). Thus \(d(u(t),J)\) is Lipschitz with
> derivative zero almost everywhere. It vanishes at \(s\), hence everywhere.
> Descending to \(H\) gives the assertion on typical lines. Continuity gives
> it on every parallel line.

See [normaliser_induction](QINilpotent/PaperII/Shared/Normalisers.lean),
[curve_in_coset](QINilpotent/PaperII/Shared/Curves.lean) and
[along_of_ae](QINilpotent/PaperII/Shared/ParallelLines.lean).
The tower consists of closed subgroups. The exceptional set can be chosen
separately for each direction.

<a id="ii-differentiability-and-preservation-of-null-sets"></a>

### Differentiation and null sets before red:normal

Lean proves the needed self-map case of Pansu differentiation directly
in [Pansu](QINilpotent/PaperII/Differentiation/Pansu.lean). The citation
may remain in the manuscript. A short alternative for the uniqueness
argument before red:module is as follows.

> Let \(f,g\) be Lipschitz curves with the same first projection.
> At a fixed parameter \(s\) form
> \[
> w(t)=f(s)^{-1}f(t)g(t)^{-1}g(s).
> \]
> Its first projection vanishes, and \(d(w(t),1)=O(|t-s|)\) by the
> triangle inequality. Every coordinate of \(\log w(t)\) is therefore
> \(O(|t-s|^2)\) near \(s\). Smooth multiplication shows that
> \(\log(f(t)g(t)^{-1})\) has derivative zero at \(s\). This holds
> for every \(s\), so the two curves differ by a fixed left translation.

See [curve_quotient](QINilpotent/PaperII/Differentiation/Uniqueness.lean).
Only a bound from the fixed point is used for \(w\). Right translation
need not be Lipschitz. Two further optional arguments avoid additional
background.

* [limitAt.bijective](QINilpotent/PaperII/Shared/Blowup.lean) uses compactness.
  The rescaled maps fix the identity and have the same two Lipschitz bounds.
  The preimages of a fixed point lie in a compact ball. Along a converging
  subsequence of preimages the direct Lipschitz bound and pointwise convergence
  show that the limit is a preimage under the differential.
* [lipschitz_null](QINilpotent/PaperII/Shared/Haar.lean) uses the covering
  lemma for balls. For a map with Lipschitz constant \(K\), pull Haar measure
  back by the dilation of factor \(4(K+1)\). This gives a Haar measure
  \(\nu\) with the same null sets. Cover a null set by balls inside an
  open set of arbitrarily small \(\nu\)-measure. Select disjoint balls
  whose fourfold enlargements cover the set. The Haar measure of the image
  of each enlargement is at most the \(\nu\)-measure of the original ball.
  The summed estimate proves the assertion.

<a id="ii-iteration-at-a-fixed-base"></a>

### Iteration in red:shift

The fixed-base estimate suffices for the iteration paragraph. The uniform
bounds are still used elsewhere. An optional replacement follows.

> Fix \(y\) and write \(b\) for the translating group element. If a
> projection of the displacement is constant on \(I_E\)-cosets, it adds
> along the orbit of \(F(y)\). After \(n^j\) iterations its value is
> multiplied by \(n^j\). On the other hand
> \[
> d(b^{n^j}y,y)\leq 2d(y,1)+n\,d(b,1)
> \]
> by left invariance and homogeneity. Applying the Lipschitz first
> projection of \(F\) and letting \(n\) tend to infinity proves vanishing.

See [powerScale.growth and projection_zero](QINilpotent/PaperII/Shared/Iteration.lean).

<a id="ii-test-invariant-coordinates-against-a-vector"></a>

### Differentiating invariant coordinates in red:shift

For the first branch one may test \(v\) against \(a\in E\) immediately.
The term \([a,[u,D_Xu]]\) vanishes by \(T(E,E,E)=0\), so
\(D_X[a,v]=-T(a,X,u)\). This is zero on \(E\). Invariance, differentiation
and iteration now give \(T(a,X,u)=0\) for all \(X\), which is precisely
what is needed in the next paragraph. The stronger intermediate inclusion
in \([E,E]+W_c\) is unnecessary for this implication.

The following sentence explains why the derivatives used here are defined
on every line after cancellation.

> Whenever the right hand side is continuous, integrate the identity on
> almost every parallel line over a fixed interval. Both endpoint values
> and the integral depend continuously on the base point, so the identity
> holds on every parallel line. Differentiating the integral gives the
> asserted derivative everywhere.

See [aeAlongDeriv.upgrade](QINilpotent/PaperII/Shared/LineIntegration.lean),
[first_case](QINilpotent/PaperII/Shared/ShiftDerivatives.lean) and
[contactAt.third](QINilpotent/PaperII/Shared/Contact.lean). With the
convention \(w(g)(a)=[a,v(g)]\), the corrected coordinate is
\(z+\frac12w(1)(u)+w(1)(p(g))\), in agreement with the manuscript.

<a id="ii-horizontal-integration-from-baire-s-theorem"></a>

### Horizontal integration in red:shift

[horizontal_bound](QINilpotent/PaperII/Shared/HorizontalBounds.lean)
uses Baire category to avoid needing uniformity in the direction.
For a continuous observable \(f\), let
\[
 A_n=\{g:d(f(x\delta_r g),f(x))\leq nr
                 \text{ for all }x\text{ and }r>0\}.
\]
These closed sets satisfy \(A_n^{-1}=A_n\) and
\(A_m A_n\subset A_{m+n}\). Their union contains every horizontal
exponential by the separate derivative bounds, and hence is the whole
group by algebraic generation. Some \(A_n\) has interior. Thus \(A_{2n}\)
contains a ball about the identity, and rescaling gives the Lipschitz
bound. This is an alternative formal proof of the horizontal integration
step. The manuscript's shorter path argument can remain.

<a id="ii-one-argument-for-the-translation-parameters"></a>

### Translation parameters in red:shift

The weight argument below treats all three cases of the degree at once.
It also allows us to keep the chosen graded differential \(\widehat A\)
throughout the proof. In this version the earlier induction hypothesis
transfers each deeper factor through \(\widehat A\). No inverse
postcomposition is needed. The manuscript's separate degree arguments
can be retained. Here is an optional replacement for the calculation
after vanishing of the first coordinate.

> Put \(b(t)=\exp(tb)\) and \(d_x(t)=F(x)^{-1}F(xb(t))\). Write
> \(w(h)(a)=[a,v(h)]\), so \(w\) records the second coordinate modulo
> \(W_c\). The fixed left translation has parameters
> \(w(F(b(t)))\) and \(z(F(b(t)))\), since \(F(1)=1\). They are
> continuous and additive in \(t\). On interchanging \(x\) and
> \(b(t)\) the logarithm of \((xb(t))^{-1}b(t)x\) has only terms of degree greater than \(j\).
> Transfer it by induction. Conjugation through degree three gives
> \[
> \begin{aligned}
> w(d_x(t)) &= w(F(b(t))),\\
> z(d_x(t))-z(F(b(t))) &=
> w(\widehat A b(t))(A p(x))-w(F(b(t)))(pF(x)).
> \end{aligned}
> \]
> Thus at each fixed \(x\) the two coordinates of the right increment
> are linear in \(t\). Let \(h(t)\) be one such coordinate of weight
> \(k\), evaluating \(w\) at a fixed vector when \(k=2\). Since
> \(b(r^j)=\delta_r b(1)\), the rescaled increments stay in a fixed
> compact ball. Hence
> \[
> r^j\|h(1)\|=\|h(r^j)\|\leq C r^k\qquad(r>0).
> \]
> A nonzero coefficient forces \(j=k\) by considering both ends of the
> positive half-line. In all cases \(h(r^j)=r^k h(1)\).
> The difference of the two third coordinates in the display therefore
> scales with weight three, whilst the right hand side scales with
> weight two. It vanishes. The right increment is now independent of
> \(x\) in the quotient. Its rescalings have the same coordinates.
> Evaluating at the chosen differentiation point identifies it with
> \(q\widehat A b(t)\). This gives both translation identities.

The formal calculation is in
[Increments](QINilpotent/PaperII/Shared/Increments.lean),
[Weights](QINilpotent/PaperII/Shared/Weights.lean) and
[MotionLine](QINilpotent/PaperII/Shared/MotionLine.lean).
The cancellation also gives the bracket comparison directly.

<a id="ii-choice-of-the-first-invariant-space"></a>

### Choosing the first invariant space in red:minimal

One can dispense with the initial choice of a minimal invariant
subspace. Minimality of the **horizontal rank of the example** is still
needed. The following replaces the choice of E and the first application
of translation comparison.

> Let \(E\) be any nonzero proper invariant subspace. If \(D_E\ne0\),
> apply translation comparison to \(D_E\). Indeed \(D_E\) is invariant,
> and \(T(D_E,D_E,D_E)=0\) by its definition. This places the
> displacement in \(K(D_E)\). If \(D_E=0\), the leaf generated by
> \(E\) has nonzero third layer and zero passive kernel. Its smaller
> horizontal dimension gives affinity by minimality, and comparison
> places the displacement in \(K(E)\). In either case we start the
> descent with a proper invariant space, since \(K(W)=V\) implies
> \(W\subset C(T)\subset S=0\).

See [reduce_invariant](QINilpotent/PaperII/Shared/InvariantReduction.lean).
At a stable F, \(T(F,V,D_F)=0\) places \(D_F\) in the common kernel
of the restricted tensor. The reverse inclusion holds by Jacobi.
This identifies the tensor quotient with the common-kernel quotient
used in Paper I. See [stable_quotient](QINilpotent/PaperII/Shared/LeafTensor.lean).
The [smaller quotient](QINilpotent/PaperII/Carnot/Smaller.lean) and [passage to lower horizontal rank](QINilpotent/PaperII/Minimal/Irreducible.lean) identify the corresponding Carnot quotient.

<a id="ii-growth-and-lifting-at-the-end-of-the-reduction"></a>

### The end of red:minimal

The following paragraph explains the growth and lifting steps.

> For each \(x\), \(r^{-1}u(\delta_r x)\) is polynomial in \(r\)
> because \(u(1)=0\). It is bounded on the positive half-line by the
> Lipschitz bound, and tends to zero at zero by normalisation, so it
> vanishes. Thus \(pF=p\), and every first block at a differentiation
> point is the identity. Apply the coset lemma to each horizontal
> line. Its first projection is injective, so
> \(F(g\exp X)=F(g)\exp X\). Generation and \(F(1)=1\) finish the proof.

See [identity_of_polynomial](QINilpotent/PaperII/Shared/PolynomialRays.lean)
and [unique_lift](QINilpotent/PaperII/Shared/Lifting.lean). This last
argument is for the normalised bilipschitz map with almost-everywhere
differentiation. The general horizontal path-lifting assertion elsewhere
in the manuscript has wider scope.

<a id="ii-induction-retaining-the-character-hypothesis"></a>

### Induction on the step in red:module

This is an optional simplification of the algebraic proof. One can
keep the character hypothesis throughout the induction and use the
faithful operator algebra in each step. This avoids separate arguments
with presentations, minors and the enveloping algebra of the derived
ideal. Suggested replacement for the first two paragraphs of the proof.

> Let \(M\) be the graded module on the unknowns modulo the rows,
> over the complex enveloping algebra. It admits no one-dimensional
> quotient with nonzero character, since the images of the unknowns
> in such a quotient would solve the character equations. We show by
> induction on the step that any finitely generated graded module,
> bounded below and with this property, is finite dimensional.
>
> Let \(A\subset\operatorname{End}(M)\) be the unital algebra generated
> by the last layer. It is commutative. In step one \(M\) is already
> finite over \(A\). Otherwise the quotient by the images of the last
> layer still has the character property, so is finite dimensional by
> induction. Lift a homogeneous basis. Since the last layer has positive
> degree, induction on degree shows that the lifts generate \(M\) over
> \(A\).
>
> At any maximal ideal of \(A\) the fibre is nonzero by Nakayama's
> lemma and faithfulness, and finite dimensional over \(\mathbf C\)
> by the Nullstellensatz. It carries the action of the Lie algebra
> since \(A\) is central. Each element of the last layer acts by a
> scalar. In step one the scalars vanish by the character property,
> and in higher step by taking traces of commutators. Thus the
> generators of \(A\) lie in every maximal ideal, hence are nilpotent.
> It follows that \(A\), and therefore \(M\), is finite dimensional.

Lean uses all iterated commutators of the appropriate length as the
generators of the last layer. See
[finite_dimension](QINilpotent/PaperII/FiniteType/Module.lean) and
[left_identities](QINilpotent/PaperII/FiniteType/LeftIdentities.lean).

<a id="ii-a-global-proof-using-word-identities"></a>

### A direct global argument for red:minimal

The formal proof uses just the word identities in red:module for this
application. This is an optional alternative to invoking its full local
distributional conclusion. It also avoids a comparison of ordinary and
weighted degrees for the unknown \(u\). The manuscript proof still
applies once the local result has been established.

> Here is the global argument. Test a scalar component \(f\) of \(u\)
> against a smooth compactly supported \(\phi\). Put
> \(\phi_t(y)=\phi(y\exp(-tX))\). Each successive derivative of
> \(\langle f,\phi_t\rangle\) is obtained by replacing \(f\) by its
> corresponding weak derivative. The first is uniformly bounded in
> \(t\), since after a change of variables the pairing is Lipschitz
> with constant at most \({\rm Lip}(f)d(1,\exp X)\|\phi\|_1\).
> A sufficiently high derivative vanishes. Thus the first derivative
> is constant, and \(D_Xf=f(\,\cdot\,\exp X)-f\).
> The latter function is continuous and bounded, and all sufficiently
> long words kill it by the same identities. Pair it against translates
> of \(\phi\) in any horizontal direction. These bounded polynomials
> are constant. Consequently \(D_X f\) is invariant under every such
> translation, and hence constant by generation. Horizontal increments
> of \(u\) are therefore constant. Along each horizontal line they
> depend linearly on the parameter by continuity. Generation gives
> \(u(\delta_r x)-u(1)=r(u(x)-u(1))\), as required.

In [Integration](QINilpotent/PaperII/Weak/Integration.lean) the
integration is against right Haar measure. This makes the change of
variables immediate. The successive derivative argument uses
[Bounded](QINilpotent/PaperII/Weak/Bounded.lean) and
[Estimates](QINilpotent/PaperII/Weak/Estimates.lean), with the mixed
word bound applied in [Liouville](QINilpotent/PaperII/Weak/Liouville.lean).

<a id="ii-algebraic-dual-of-the-two-test-systems"></a>

### The algebraic test dual in red:module and red:gradient

This optional change of proof links the two lemmas. For the gradient
estimate it gives an explicit order of cancellation and control of
supports. The argument for red:module uses the full algebraic dual of
the test space, so that one can use separation in a vector space
quotient without having to prove closedness of a differential range.

> In fact the word bound implies polynomiality for every linear
> functional on tests. To see this, write an ordinary derivative in
> a direction of weight \(k\) as a sum of terms \(p_j X_j\), with
> \(X_j\) left invariant of weight \(j\) and \(p_j\) homogeneous of
> weight \(j-k\). This follows by dilating the frame. Smooth functions
> of negative weight vanish, so in particular \(X_jp_j=0\). The same
> formula holds on the dual. A word of weight \(n\) applied to a
> functional killed by horizontal words of length \(n\) vanishes,
> by expanding brackets. Hence each ordinary derivative lowers the
> word bound by at least one. Indeed, each derivative falling on
> \(p_j\) in the Leibniz rule spends one unit of its weight, and the
> derivatives reaching the functional include \(X_j\).
>
> Now use induction on the ordinary word bound. A functional with all
> first derivatives zero is constant. Locally this follows by writing
> mean-zero tests as divergences with support in a slightly larger ball,
> and the constants agree on overlaps. In the induction step the first
> derivatives are polynomials, so the Euler derivative is represented
> by a polynomial without constant term. Divide each homogeneous part
> by its ordinary degree and subtract the resulting polynomial from the
> functional. The remainder \(R\) satisfies \(ER=0\). For any ordinary
> derivative of order \(k>0\) one has \(E\partial^kR=-k\partial^kR\).
> Descending from the word bound now shows that all first derivatives
> vanish. This proves polynomiality, of ordinary degree strictly less
> than the word bound.

The support assertion in the base case can be seen as follows. In
a ball centred at zero subtract the mass of one test times the other
from their convolution. The fundamental theorem of calculus on each
translation segment gives a divergence supported in the doubled ball.
Interchange the tests to cancel the convolution. See
[LocalConstant](QINilpotent/PaperII/Polynomial/LocalConstant.lean),
[Ordinary](QINilpotent/PaperII/Polynomial/Ordinary.lean) and
[Horizontal](QINilpotent/PaperII/Polynomial/Horizontal.lean).

Suggested replacement of the kernel decomposition in red:gradient

> A compactly supported smooth kernel annihilating the ordinary
> polynomials of degree less than \(m\) is a sum of horizontal
> derivatives of order \(m\) of compactly supported smooth functions.
> Otherwise a linear functional on the quotient of the test space
> by these sums detects the kernel. This functional is killed by
> all horizontal words of length \(m\), hence is represented by a
> polynomial of degree less than \(m\), a contradiction.
>
> Start with any test of mass one. For \(j=1,\ldots,c(m-1)\) replace
> it by \((2^j\chi-\chi_2)/(2^j-1)\). This preserves the mass and all
> previous cancellations, and kills the moments of weight \(j\).
> Thus \(\chi-\chi_2\) annihilates all ordinary polynomials of degree
> less than \(m\).

This applies when \(m\geq1\). See [Decomposition](QINilpotent/PaperII/Kernel/Decomposition.lean)
and [Moments](QINilpotent/PaperII/Kernel/Moments.lean).

<a id="ii-order-of-differentiation-and-endpoint-limits"></a>

### The order of differentiation and the endpoint limits in red:gradient

The following optional change saves one moment calculation. It also
gives the weak version of the estimate without an approximation by
smooth functions of compact support. It does not change the constant
between the smooth and weak estimates.

> Decompose \(\chi-\chi_2\) itself into transposed words of length \(m\).
> For fixed \(r\) apply the word identities in the variable \(y\) to
> \(u(g\delta_r y)\). The right hand sides are
> \(r(\mathcal L u)(g\delta_r y)\). Transposing all derivatives onto
> the tests therefore gives
> \[
>        T(\chi_r-\chi_{2r})u=r\,T(K_r)\mathcal L u
> \]
> for a fixed smooth compactly supported matrix kernel \(K\).
> Differentiate this identity in \(g\). On the right one obtains
> \(T(L_r)\mathcal L u\), with \(L=-D_X^{\rm right}K\) of integral
> zero. This argument only needs the original first derivatives of
> \(u\). More precisely, for any \(z\in L^2\) one may apply the
> identities to the scalar matrix coefficients
> \(y\mapsto\langle z,u(\,\cdot\,\delta_r y)\rangle\).
>
> At the large-scale end of the telescoping sum use
> \(\|D_X T(\chi_R)u\|_2\le R^{-1}\|D_X^{\rm right}\chi\|_1\|u\|_2\).
> At the other end, \(T(\chi_r)u\to u\) in \(L^2\). The derivative
> bound passes to the limit by first taking differences along the
> one-parameter group. Indeed a weak derivative \(D_Xu=w\) in \(L^2\)
> gives the identity
> \[
> u(\,\cdot\,\exp(tX))-u=\int_0^t w(\,\cdot\,\exp(sX))\,ds
> \]
> in \(L^2\), as one sees by testing against smooth compactly supported
> functions. Strong continuity of translations now gives convergence
> of the difference quotients in \(L^2\).

The transfer argument is checked in
[Reduction](QINilpotent/PaperII/Gradient/Reduction.lean) and
[Representation](QINilpotent/PaperII/Gradient/Representation.lean).
The endpoint steps are in [Limits](QINilpotent/PaperII/Gradient/Limits.lean),
[Generator](QINilpotent/PaperII/Gradient/Generator.lean) and
[the Sobolev argument](QINilpotent/PaperII/Sobolev/Generator.lean).

<a id="ii-divergence"></a>

## Paper II §3, red:closed and red:cofactor — optional common proof

The Lipschitz pullback results in the cited preprint can be avoided
here. This is a simplification of the dependencies. No change of
statement is needed. After the smoothing paragraph one could write

> Let \(C\) be a cycle of weight \(q\) and \(\omega\) a closed form of
> weight \(q-1\), in consecutive degrees. For smooth scalar functions
> \(\chi,\eta\), the first compactly supported, integrate
> \(d(\chi f_t^*(\eta\omega))\) on the left translates of \(C\).
> The integral vanishes. Indeed the bracket terms give the boundary
> of \(C\), and the derivatives of the coefficients integrate to zero
> by right invariance of Haar measure. Split each scalar differential
> into its homogeneous parts. A part of weight \(j\) gives excess
> weight \(j-1\), whether the differential falls on \(\chi\) or
> \(\eta\). Thus only the horizontal parts survive as \(t\to0\).
> Writing \(A=D_P f\), we obtain
> \[
>  \int \eta(f)\,(d_H\chi\wedge A^*\omega)(C)
>   + \chi\,\big(A^*(d_H\eta\wedge\omega)\big)(C)=0.
> \]
> For the target identity take \(\chi=1\) near the inverse image of
> the support of \(\eta\) and change variables. For the source identity
> take \(\eta=1\) and use the volume cycle.

The calculation is checked in [Divergence](QINilpotent/PaperII/Forms/Divergence.lean),
[Sides](QINilpotent/PaperII/Forms/Sides.lean) and
[Target](QINilpotent/PaperII/Forms/Target.lean).
If adopting this proof, also change [the introduction](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/introduction.tex#L149).
One could write “The pullback theorem of the same authors applies here.
For completeness we derive the two divergence identities directly by
smoothing.” Keep the citation for context.

<a id="ii-degree"></a>

## Paper II §§3, 16, use the signed volume integral for the two degree arguments

Here is a common convention for orientation and the display
labelled short:degree. For each proper locally Lipschitz
self-map \(f\) in these arguments put
\[
  I_f(\eta)=\int(\eta\circ f)\det D_P f .
\]
Use degree \(a\) to mean \(I_f(\eta)=a\int\eta\) for every compactly
supported smooth \(\eta\). For the bilipschitz maps call degree one
orientation preserving. The proof needs only this integral convention.

In a continuous uniformly proper family choose a compactly supported
smooth cut-off equal to one near all preimages of the support of \(\eta\).
For two smooth approximations sufficiently close to a given member on
the support of the cut-off, interpolate linearly in logarithmic coordinates.
For the ordinary signed volume integral with this cut-off the derivative
along the interpolation vanishes by Stokes. The term differentiating
the cut-off vanishes since the interpolation misses the support of
\(\eta\) there. Pass to the original maps by the equal-weight smoothing
formula. This proves local constancy in the parameter for each \(\eta\).
No differentiability in the parameter is needed for the original family.

The based rescalings at a Pansu point of a bilipschitz map give such a
family through the limiting graded isomorphism. The sign of its determinant
therefore gives the degree. Conjugates of translations join the identity
through a family with jointly continuous inverses on a compact parameter
interval. For the projection \(h\) in §16 use rescalings at infinity
and the linear preimage bound. This gives degree of absolute value one
even though the projection can have singular differential.

See [stability](QINilpotent/PaperII/Degree/Stability.lean),
[comparison](QINilpotent/PaperII/Degree/Comparison.lean),
[invariance](QINilpotent/PaperII/Degree/Invariance.lean),
[the tangent map](QINilpotent/PaperII/Degree/Tangent.lean),
[orientation](QINilpotent/PaperII/Degree/Orientation.lean) and
[the projection](QINilpotent/PaperII/AuditDegree/Theorem.lean).

<a id="ii-use-a-single-target-translation"></a>

## Paper II §3, red:zero — optional shorter normalisation

The two path comparisons needed here and for red:jets have a common
proof. A single target translation suffices. There is no need to change
the statement. A possible replacement for the normalisation paragraph
is as follows.

> Put \(u=pF-p\) and for \(g\in B_1\) set
> \[
>  k_g(y)=\log(y^{-1} F(g)^{-1} F(gy)),\qquad
>  w_g(y)=k_g(y)-i(u(gy)-u(g)),
> \]
> where \(i\) includes the horizontal space in the Lie algebra. Both
> vanish at the identity. Join the identity to each \(y\in B_5\) by
> horizontal segments with uniformly bounded number and lengths.
> The paths lie in a fixed ball. On that ball \(k_g\) is uniformly
> bounded by the Lipschitz bound. Since \(\psi(0)=I\), the contact
> equation gives, for bounded horizontal velocities \(X\),
> \[
>   |D_X w_g(y)|\le C|k_g(y)|
>     \le C'(|w_g(y)|+|u(gy)|+|u(g)|).
> \]
> Apply Grönwall's inequality to the square along each segment and
> integrate over \(g\in B_1\). Right invariance bounds the integrals
> of both forcing terms by \(D^2\) after squaring, provided \(L\)
> contains the translated paths. Fubini justifies the contact equation
> for almost all initial points along each fixed path. Thus
> \(\int_{B_1}|k_g(y)|^2\,dg\le CD^2\) for each \(y\in B_5\).
> Integrating in \(y\) gives a single \(g\in B_1\) for which the
> integral over \(B_5\) is at most \(C'D^2\). Translate the target by
> \(gF(g)^{-1}\) and put \(x=gy\). This proves the claimed bounds
> on \(B_4\).

For the compactness argument keep the first layer. The same proof
bounds the full squared displacement by the integral of the squared
horizontal gradient error on a fixed enlargement. For red:jets use
the rescaled map at \(g\) with the centres held fixed. See
[Control](QINilpotent/PaperII/Paths/Control.lean),
[Endpoints](QINilpotent/PaperII/Paths/Endpoints.lean) and
[Normalisation](QINilpotent/PaperII/Paths/Normalisation.lean).

A further simplification in red:caccioppoli is to integrate over all
centres in \(B_{(s+t)/2}\). For each fixed relative point in the
smaller ball the translated domain contains \(B_s\), and for each
one in the enlarged ball it lies in \(B_t\). Right invariance and
Fubini then give the same estimate as the covering argument. See
[Averaging](QINilpotent/PaperII/Energy/Averaging.lean) and
[Absorption](QINilpotent/PaperII/Energy/Absorption.lean).

<a id="ii-prove-decay-with-finitely-many-moments"></a>

### A quantitative version of red:decay

Optional proof variant, with the same conclusion. In the compactness
paragraph one can work with finitely many moments of the horizontal
displacement. The higher components are used only distributionally.
Here is a possible replacement after the normalisation.

> Work on a fixed interior ball, rescaled to \(B_2\). Write \(e\)
> for the square root of the energy on the fixed enlargement,
> \(k=\log(g^{-1}F(g))\) and \(u=k_1\). We have
> \(\|k\|_2\le Ce\) and \(\|k\|_\infty\le C\). Thus the error
> in each linearised contact equation, against a fixed test, is
> \(O(e^2)\). Consider the family of all the centred maps and
> apply any linear functional on scalar families vanishing on
> \(O(e^2)\). This gives an exact distributional solution.
> By the first three equations and Lemma~\ref{red:module}, its
> first component is polynomial of uniformly bounded degree.
> Let \(m(\zeta)\) collect the moments against a basis of these
> polynomials in exponential coordinates. If \(m(\zeta)=0\), then
> every such functional kills \(\int\zeta u\) componentwise.
> Hence \(\int\zeta u=O_\zeta(e^2)\) by linear separation.
> Split the moment map over its image. On this finite-dimensional
> complement the bound on \(\|u\|_2\) gives
> \[
>     \big|\textstyle\int\zeta u\big|
>       \le C|m(\zeta)|e+C_\zeta e^2 .
> \]
> Take for \(\zeta\) the difference of two left translates of one
> non-negative smooth mollifier of mass one, supported initially
> in \(B_r\), with \(r\le\theta\). The centres are in
> \(\overline B_{2\theta}\), so the moments are \(O(\theta)\).
> At fixed width and radius take a finite uniform \(\theta\)-net
> of the translates. Passing from this net to all translates costs
> \(O(\theta e)\) by the same bound on \(\|u\|_2\). For sufficiently
> small \(e\) the smoothed function therefore differs from its value
> \(b\) at the identity by at most \(C'\theta e\) on this ball,
> with \(C'\) independent of the width and radius.
>
> The horizontal path estimate gives
> \(\int_{B_{2\theta}}|u(gy)-u(g)|^2\,dg\le Cr^2 e^2\)
> for \(y\in B_r\), so averaging gives the same bound on the
> squared smoothing error. Choose \(r\le\theta\) with
> \(r^2\le\theta^2|B_{2\theta}|\) before choosing the threshold
> on \(e\). Then
> \(\int_{B_{2\theta}}|u-b|^2\le C''\theta^2|B_{2\theta}|e^2\).
> Apply \eqref{red:caccioppoli} and undo the fixed rescaling.

See [Vanishing](QINilpotent/PaperII/Decay/Vanishing.lean),
[Uniform](QINilpotent/PaperII/Decay/Uniform.lean) and
[Rescale](QINilpotent/PaperII/Decay/Rescale.lean).

<a id="paper-ii-energy"></a>

<a id="ii-chart-identity-by-a-limit"></a>

## Paper II §4, red:orbit — optional proof of the chart identity

This elaborates the limiting argument. It also avoids invoking analytic
continuation for linear conditions. No statement changes.

> We shall use the following observation twice. Any neighbourhood of
> the identity in \(\mathcal A^0\) spans the same vector space of
> operators as the whole component. Indeed, take the neighbourhood
> open. Differentiate \(A\exp(tX)\) at zero for \(A\) in the neighbourhood.
> Its span is therefore stable under right multiplication by
> \(\mathfrak a\), hence under right multiplication by exponentials.
> These generate the component.
>
> Here is the contraction underlying the second equality
> in \eqref{red:chart}. Write \(E=E_i\), \(\Pi=\Pi_i\) and
> \(D|_E=dI\). On the cyclic space \(S_i\) we have
> \[
>      e^{-td}\exp(tD)v\longrightarrow\Pi v.
> \]
> It suffices to check this for \(v=Au\), with \(u\in E\) and
> \(A\) near the identity. By the local product write
> \(v=\exp(X)w\) with \(X\in\mathfrak u_-\) and \(w\in E\).
> Then \(\Pi v=w\) by transposition, and the left hand side equals
> \(\exp(\operatorname{Ad}(\exp(tD))X)w\), which tends to \(w\).
>
> Now let \(F\) be a transverse plane in the orbit. Write
> \(\exp(tD)F=k_t E\) with \(k_t\in K_0\) and pass to a subsequence
> along which \(k_t\to k\). Applying \(k_t^{-1}\) to the preceding
> limit for \(v\in F\) gives \(k^{-1}\Pi F\subset E\).
> Thus \(k^{-1}E=E\) by transversality. As \(k_tk^{-1}\to I\),
> the local product puts \(k_tE\) in the lowering chart for large
> \(t\) along this subsequence. Conjugate back by \(\exp(-tD)\).

See [Linear](QINilpotent/PaperII/MatrixGroup/Linear.lean),
[Limit](QINilpotent/PaperII/Orbit/Limit.lean) and
[Chart](QINilpotent/PaperII/Orbit/Chart.lean). In Lean an ultrafilter
takes the compact limit. In the last paragraph transversality means
that the restriction of \(\Pi\) to \(F\) is invertible.

<a id="ii-reduce-the-two-coefficient-tests"></a>

## Paper II §4, red:test — optional reduction of the two criteria

The reduction from the second criterion to the first only needs
non-negativity on right translates. The following variant also works
for a direction in the derived algebra without a symmetry assumption.

> Write \(P(A)=\ell(\rho(A)w)\) on a direct sum of homology groups.
> Choose a basis \(w_i\) of the span of \(K_{\mathcal G}w\) from
> that orbit. Put \(y=\sum_i\|\lambda_i\|w_i\), with \(\lambda_i\)
> the coordinate functionals on the span. For every linear functional
> \(f\) non-negative on the orbit, we have
> \(f(x)\le\|x\| f(y)\) throughout the span. Applying this to
> \(f\circ\rho(k)\) at \(\rho(k^{-1})w\) gives
> \(f(w)\le\|w\| f(\rho(k)y)\).
> Let \(u\) be the point of least norm in the closed convex hull
> of \(K_{\mathcal G}y\). It is fixed by \(K_{\mathcal G}\)
> and satisfies \(f(w)\le\|w\| f(u)\).
> Now take \(f=\ell\circ\rho(\exp(tH))\). If \(d\rho(H)u=0\),
> the right hand side is constant in \(t\), a contradiction.

See [Domination](QINilpotent/PaperII/Detection/Domination.lean),
[Fixed](QINilpotent/PaperII/Detection/Fixed.lean) and
[Unbounded](QINilpotent/PaperII/Detection/Unbounded.lean).
The proof continues in the direct sum, so there is no need to choose
one summand. The manuscript's original hypotheses suffice unchanged.

<a id="ii-the-relative-interior-and-the-retraction"></a>

## Paper II §4, red:face — the relative-interior step

Here is an optional argument which uses the retraction twice. It
explains why the conclusion passes to homology without choosing a
presentation of a class by weight vectors in a free algebra.

> Let \(S\) be the weights on the chosen minimal face, exposed by
> \(D_0\) at height \(a\). Thus \(\nu(D_0)=qa\), since the
> original class is an eigenvector for \(D_0\). Suppose
> \(\chi(Z)\le b\) on \(S\), with strict inequality somewhere.
> For small positive \(t\), the maximum of \(D_0+tZ\) on all
> letters is at most \(a+tb\). Equality is possible only on
> the proper subface cut out by \(\chi(Z)=b\). Its horizontal
> space has dimension at most one by minimality.
>
> The renormalised flow of \(D_0+tZ\), with \(a+tb\) subtracted
> on the first layer, therefore converges to a homomorphism
> factoring through a line or zero. It tends to zero on homology
> of weight \(q\ge2\). On the \(\nu\)-space its multiplier at
> time \(s\) is
> \(\exp(s(\nu(D_0+tZ)-q(a+tb)))\).
> Consequently \(\nu(Z)<qb\). This is precisely the strict
> supporting inequality for \(\nu/q\) in the relative interior.
> Taking \(Z=-H\), \(b=0\) gives \(\nu(H)>0\).
> A normaliser fixing \(\nu\) must preserve the face, for otherwise
> the transported supporting inequality would be strict somewhere
> on \(S\) but an equality at \(\nu/q\).

See [Projection](QINilpotent/PaperII/Face/Projection.lean),
[Bound](QINilpotent/PaperII/Face/Bound.lean) and
[Interior](QINilpotent/PaperII/Face/Interior.lean).

<a id="ii-recognise-a-coset-assignment"></a>

## Paper II §5, recognising a coset assignment before red:retract

The proof in Lean replaces the local product charts and invariance of
domain by two applications of results already available in the argument.
No change to the statement is proposed. See
[Lines](QINilpotent/PaperII/Assignment/Lines.lean),
[Comparison](QINilpotent/PaperII/Assignment/Comparison.lean) and
[Intersection](QINilpotent/PaperII/Assignment/Intersection.lean).

> Put \(E=E_j\), \(H=H_E\), and let \(C_i\) be the essential support
> of the event that the inverse differential takes \(E\) onto \(E_i\).
> For each non-empty \(C_i\) choose a graded differential \(A_i\) of
> \(F^{-1}\) on this event. Put \(U_i=A_i^{-1}F^{-1}\).
> Along almost every translate of each fixed generator line of \(H\)
> through a point of the event, almost every point still belongs to
> the event, hence to \(C_i\). Continuity and the line argument of
> Lemma~\ref{red:normal} put the entire line in \(C_i\) and its
> \(U_i\)-image in a left coset of \(H\). Both conditions are closed
> in the basepoint and therefore hold throughout \(C_i\).
> Multiplying generators and taking closures gives
> \(U_i(xH)\subset U_i(x)H\) for \(x\in C_i\).
>
> If \(x\in C_i\cap C_k\), the map \(z\mapsto U_i(x)^{-1}U_i(xz)\)
> embeds \(H\) bilipschitzly in \(H\cap A_i^{-1}A_k H\). This closed
> subgroup has positive Haar measure in \(H\), since a Lipschitz map
> on a subset of \(H\) preserves null sets, applied here to the
> inverse on the image. Steinhaus's theorem makes it open and
> connectedness makes it all of \(H\). Thus \(E_i\subseteq E_k\)
> by horizontal projection, and equality follows by symmetry.
> The finitely many closed supports cover by density. Connectedness
> of the ambient group finishes the proof.

<a id="ii-parity-from-the-dimensions-of-word-spaces"></a>

## Paper II §5, red:parity — optional simplifications

The coefficient argument needs only the actual dimensions of the spaces
of right-nested words. One may separate all these spaces at once by the
automorphism with horizontal eigenvalues \(2,3\) since \(2^i3^j\) determines
\((i,j)\). See [Plane.grading](QINilpotent/PaperII/Bigrading/Plane.lean).

In the second paragraph, after choosing \(m\), one may replace the
calculation with two occurrences of \(y\) by the following argument
([Edge.reduce](QINilpotent/PaperII/Parity/Reduction.lean)).

> We may suppose that no unequal even-even Lie bidegree occurs. In
> particular \((2m,2)\) is absent. If \((2m-1,2)\) is also absent,
> the coefficient at \((2m,2)\) is \(-1\). Indeed, in the product
> without \(1-X\), the two coefficients at \((2m,2)\) and \((2m-1,2)\)
> are \(0,1\), respectively. The unique pair of distinct first-row
> factors reaching the latter degree has indices \(m-1,m\). Otherwise
> remove the outer letter of a non-zero right-nested word at \((2m-1,2)\).
> Since \((2m-1,1)\) is absent, \((2m-2,2)\) occurs. Thus \(m=2\) and
> \((3,2)\) occurs.

The Jacobi induction also allows the argument with \(\operatorname{ad}Z_2\)
for **all** \(n\ge2\), once \(B_{0,1}=0\) is known. The calculation
\(B_{2,n-2}=B_{0n}\) works for either parity. Lean omits the factor
\(1/2\) in \(D\) and numbers the diagonal brackets from zero.
See [Cubic](QINilpotent/PaperII/Cubic/Same.lean).

An alternative to the last two coefficient extractions is to factor
out every leading monomial from the \(d+1\) positive-difference factors.
With \(T=d(d+1)/2\), label each old monomial \(X^iY^j\) by
\(u=d+1+j-i,\ v=j-T+du\). The transformed polynomial is, up to sign,
\[
   \prod_{l=0}^{2d+1}(1-Uz^l)\prod_{l=1}^r(1-z^l).
\]
For \(r\ge3\) only seven factors matter modulo \((U^2,z^4)\).
The coefficients at \(1,z,U,Uz^3\) are all non-zero. For odd \(d\)
one of the first two gives even \(j\), and for even \(d\) one of the
last two does. In either case \(i-j=d+1-u\) is positive and even.
The case \(d=r=2\) stays as written. See
[Parity.ladder_unequal](QINilpotent/PaperII/Parity/Corner.lean).

<a id="ii-one-estimate-for-both-components"></a>

## Paper II §5, red:two — optional common estimate on the two components

The following replacement for the proof uses the same two homology
weights as the manuscript. A suitable choice of the first coefficient
and the sum of the two transition coefficients allow both components
to be treated together. The proof uses only inequalities for integer
powers.

> Put \(d=p_0,\ q=(u-v)/2,\ w=v+q\), and \(z=|ab|\). On the
> orientation-preserving blocks the volume test is \(\Delta=z^d\).
> In bidegree \((k,k)\) choose a non-zero homology eigenvector of
> the involution \(\tau\), of sign \(\eta\). Its normalised matrix
> coefficient is \(f=\varepsilon(ab)^k\), with \(\varepsilon=1\)
> on the diagonal and \(\varepsilon=\eta\) on the other component.
> The sum of the two diagonal coefficients in the exchanged
> bidegrees, plus both transition coefficients with common multiplier
> \(1\) for even \(v\) and \(\eta\) for odd \(v\), gives a test \(g\).
> When \(f>0\) it has the same value on both components,
> \[
>   g=z^v(|a|^{2q}+|b|^{2q})
>    =2z^w+z^v(|a|^q-|b|^q)^2.
> \]
> Indeed the only odd case has \(k=3,\ v=1\), so that
> \(\varepsilon ab>0\).
>
> Between the two affine tests
> \[
>   L=\frac{(d-1)f-(k-1)\Delta}{d-k},\qquad
>   U=1+\frac{\Delta-1}{d}
> \]
> we have \(L\le z\le U\). The left inequality follows by convexity
> of \(t\mapsto z^t\) between \(1\) and \(d\), the right by Bernoulli.
> For \(\delta\le |a|,|b|\le M\) with \(\delta>0\), there is \(c>0\)
> such that
> \[
>   g-2-2w(L-1)+C(U-L)\ \ge\ c(|a|-|b|)^2 .
> \]
> If \(f>0\), use the displayed square, Bernoulli for \(z^w\) and
> \(c=\delta^{2v+2q-2}\). If \(f\le0\), then \(L\le0\) and
> \(U\ge1-1/d\ge1/2\), so one sufficiently large \(C\) works
> throughout the bounded range. All tests on the left combine to
> give zero at the identity. Finally
> \[
>    \|A-I\|_F^2=(|a|-|b|)^2+2(1+z-\operatorname{tr}A)
> \]
> on either component. Divide the preceding test by \(c\) and add
> \(2(1+U-\operatorname{tr}A)\). This proves \eqref{red:538} with
> \(B=0\).

The Frobenius norm is in the chosen two-axis basis. In Lean the sign
is obtained by symmetrising the dual pairing, which gives the same
coefficient as choosing an eigenvector. The distinct weights are
separated by one diagonal pullback. See
[Pairing](QINilpotent/PaperII/Character/Pairing.lean),
[Table](QINilpotent/PaperII/Character/Table.lean) and
[Estimate](QINilpotent/PaperII/Two/Estimate.lean).
The proof of [interpolation](QINilpotent/PaperII/Two/Powers.lean)
also works at zero. The quantitative [sign estimate](QINilpotent/PaperII/Two/Signs.lean)
gives an explicit \(C\).

<a id="ii-volume-forms-from-the-grading"></a>

## Paper II §5, red:compact — volume forms and recognition

Optional revisions. The closedness argument in the manuscript is
valid. The following variant uses the grading without computing a
trace. The quotient here is a vector space, even when the subalgebra
is not an ideal.

> Put \(K=\mathfrak q+\mathbb R v\), for \(0\ne v\in E\).
> In the two splittings above this is a subalgebra for every such
> \(v\). The form \(\omega_v\) obtained by insertion of \(v\)
> descends to a volume form on \(\mathfrak g/K\). The differential
> \(d\omega_v\) vanishes on any tuple with two entries in \(K\),
> since \([K,K]\subset K\). For homogeneous \(z\in K\) it follows
> that \(\iota_z d\omega_v\) descends to a top form on the same
> quotient. It is therefore a multiple of \(\omega_v\), and that
> multiple is zero by weight. Since \(K\) is graded, \(d\omega_v\)
> itself descends to the quotient. Its degree proves that it vanishes.

See [Vanish](QINilpotent/PaperII/FlagVolume/Vanish.lean),
[Closed](QINilpotent/PaperII/FlagVolume/Closed.lean) and
[Weight](QINilpotent/PaperII/FlagVolume/Weight.lean).

A shorter recognition argument avoids proving the exact stabiliser
identity or finiteness of the orbit of \(\mathfrak p\). Write \(R\)
for projection onto \(\mathfrak p\) along \(\mathfrak q\).

> If \(AE\ne E\), some selected bracket is carried into
> \(\mathfrak q\). It is vertical, so it kills both factors in
> \(\xi\wedge\omega_v\) for any horizontal covector \(\xi\).
> Hence the projected contraction vanishes. If \(AE=E\), put
> \(X=\widehat A|_{\mathfrak p}\) and write \(v=Xu\).
> The contraction before horizontal projection equals
> \(X\operatorname{adj}(RX)v=\det(RX)v\), since \(RXu=v\).
> This also holds if \(RX\) is singular.
>
> For fixed \(E'\) in the orbit of \(E\), take all translates of
> \(C\) by blocks sending \(E\) to \(E'\), and keep a basis of
> their span chosen among these translates. For each of these
> cycles the projected contraction is parallel to \(v\). Their
> non-zero sets have union exactly the event \(AE'=E\). Indeed
> when \(AE'=E\), the translate by \(A^{-1}\) gives back \(v\),
> and contraction is linear in the cycle. Apply the divergence
> identity and take the finite union for each direction \(v\in E\).

See [Miss](QINilpotent/PaperII/FlagVolume/Miss.lean),
[Hit](QINilpotent/PaperII/FlagVolume/Hit.lean),
[Finite](QINilpotent/PaperII/FlagVolume/Finite.lean) and
[Recognition](QINilpotent/PaperII/FlagVolume/Recognition.lean).

<a id="ii-apply-recognition-twice"></a>

### Applying recognition twice in red:compact

The first choice of subalgebras works without any condition on
the linear relations between brackets. This leads to a shorter
argument that avoids ordering ties in the higher degrees.

> First select all endpoints for the maximal sum \(\beta\).
> Every unused neutral horizontal line commutes with every neutral
> horizontal line. Thus the first splitting works, with no hypothesis
> on the \(B_a\). Recognition gives \(E=V\). In particular all
> horizontal lines are neutral and every non-zero bracket of two
> such lines has weight \(\beta\). The graph of non-zero brackets is
> a matching.
>
> A bracket in the span of the others commutes with the two lines
> of its own pair and hence with all horizontal lines. Since the
> triple is non-zero, choose one bracket independent of the others.
> Now select only its endpoints. Choose a symmetric central direction
> annihilating the two corresponding weights and no other horizontal
> weight. It annihilates \(\beta\), so the entire second layer is
> neutral. Use the second splitting directly with this direction.
> Recognition gives \(E=V\) again, leaving the two-line case.

The second application is needed only for a pair with independent
bracket. See [Matching](QINilpotent/PaperII/Pairs/Matching.lean),
[Independent](QINilpotent/PaperII/Pairs/Independent.lean) and
[Single](QINilpotent/PaperII/Pairs/Single.lean).

<a id="ii-use-the-two-test-formula-for-relations"></a>

## Paper II §5, red:relation — reusing the two-test formula

The following proof uses the divergence identity with a source and a
target test from §3. It saves a separate smoothing argument for the
product of two weak differentials. The hypotheses are unchanged.

> Take a horizontal basis \(u_j\) with dual \(\varepsilon^j\).
> For a smooth target function \(b\), put \(b_j=D_{u_j}b\).
> Use the two-cycle \(C\), the closed horizontal form
> \(\varepsilon^j L\), a compactly supported smooth source test
> \(\chi\) and the target test \(b_j\) in the two-test formula.
> Sum in \(j\). On pairing against \(C\) the factor \(L A\) can be
> replaced by \(a A\) since the other covector contracts \(C\)
> into its support. We obtain
> \[
> 0=\int a\,(d_H\chi\wedge (d_H b)_{F} A)(C)
>   +\int a\chi\sum_j (d_H b_j\wedge\varepsilon^j)_{F}
>                  ((\Lambda^2 A)C).
> \]
> The last sum vanishes pointwise wherever the graded differential
> exists. On \(X\wedge Y\) the sum of forms is \(D_{[X,Y]}b\),
> and \((\Lambda^2 A)C\) is again a relation.
> Now approximate \(\ell pF^{-1}\) by the horizontal coordinate
> of the smooth averages of \(F^{-1}\) from §3. Their horizontal
> derivatives are locally uniformly bounded and converge almost
> everywhere to the corresponding first block followed by \(\ell\).
> Pulling back by \(F\) preserves the exceptional null set in the
> sense of inverse images, and the two blocks cancel. Dominated
> convergence gives \(\int a\,(d_H\chi\wedge\ell)(C)=0\).

See [the two tests](QINilpotent/PaperII/Relation/Stokes.lean),
[the sum](QINilpotent/PaperII/Relation/Multiplier.lean) and
[the limit](QINilpotent/PaperII/Relation/Limit.lean).
In the line observation it suffices to follow the first projection.
Every increment of this projection lies in the prescribed summand,
a closed condition on the basepoint. Two different choices would
make the first projection constant on the line. The uniqueness
argument of §2 then contradicts injectivity. See
[Direction](QINilpotent/PaperII/Relation/Direction.lean) and
[Constant](QINilpotent/PaperII/Relation/Constant.lean).

<a id="ii-use-the-full-rank-pieces-on-leaves"></a>

## Paper II §5, mult:leaf — two optional simplifications

The [first assertion](QINilpotent/PaperII/Leaf/First.lean) can dispense
with Lusin's theorem. Cover the full-rank points on the sides by
countably many Borel pieces with a Lipschitz inverse on the image.
Extend each inverse \(P\) to the target, coordinate by coordinate.
If \(g\) parametrises that side and \(h\) another, then on the
preimage of this image we have \(h=g\circ P\circ h\). At almost
every such point \(P\circ h\) is differentiable and this equality
holds on a set of density one. Since \(g\) is differentiable at
the chosen inverse point, \(dh=dg\,d(P\circ h)\) there. Thus the
two image planes agree whenever both ranks are full. Membership
in an image piece is Borel by testing \(P\) and \(g\circ P\).
This also proves measurability of the plane obtained by choosing
the first applicable piece. To pass from boxes to distributions,
integrate over translates against a smooth compactly supported test,
move the translates to the test and differentiate in the scale at
zero. Opposite sides cancel except for differentiation in the
omitted direction.

In the [second assertion](QINilpotent/PaperII/Rows/Conclusion.lean)
one may replace the rows of the determinant successively. Keep the
product \(\theta\) of the other \(d-1\) differentials fixed.
If the weighted equation holds for each \(du_j\wedge\theta\),
then it holds for \(dq\wedge\theta\) whenever
\(dq=\sum_j c_j\,du_j\) with locally Lipschitz coefficients.
Indeed the product rule gives the density
\(a\sum_j dc_j\wedge du_j\wedge\theta\). The sum vanishes by the
same computation without the weight and ordinary closedness, which
also follows from the first assertion applied to the \(d\) scalar
functions. The product rule follows by approximating the test
multiplied by \(c_j\) on a compact neighbourhood of its support.
Use this for the smooth target approximants of one inverse
coordinate. Only a single differential now varies. Its convergence
against integrable compactly supported functions follows by parts
on smooth tests and the uniform Lipschitz bound. Repeating for
each row gives the source forms. This avoids a separate induction
on weak star convergence of differential products.

<a id="ii-tests-on-leaves-and-detection-of-an-event"></a>

## Paper II §5, red:graph — testing leaves and detecting an event

Two optional details in [the proof](QINilpotent/PaperII/Graph/Conclusion.lean)
may help the reader. Write \(\ell(t)\) for the exponential of the
commuting pair parametrised by \(t\in\mathbb R^2\). On the leaf
through \(g\) use the test \(\beta(t)\chi(g\ell(t))\), where
\(\beta\) is a smooth bump of integral one. Integrate in \(g\).
Right invariance factors the integrals, and the term differentiating
\(\beta\) vanishes. No choice of transversal is needed.

For a concrete countable detector take a dense sequence of covector
pairs \((\xi,\eta)\). Evaluate the vector equation on \(\eta\)
and use the indicator of the open double cone
\(\lvert\xi v\rvert<\lvert\eta v\rvert\) as the weight on lines.
For independent \(v,w\), prescribe the values of \(\xi\) on this
pair to be \(0,2\) and those of \(\eta\) to be \(1,0\).
The cone contains \(v\) and misses both \(w\) and \(v+w\)
with strict inequalities. This remains true for a pair in the
sequence, and the defect is then \(-\eta v\ne0\).

<a id="ii-one-exposing-direction"></a>

## Paper II §5, red:span — a common exposing direction

Optional replacement for the facet argument and the path through the
chamber. Use the proof in the paper up to and including the discussion
of active sets. We can retain the full weights since the symmetric
centre now acts by scalars. A proper exposed face satisfies the
positivity requirement of red:face after discarding the central part of
the exposing direction. Indeed the remaining operator has trace zero
on \(V\) and has more than one eigenvalue.

> Let \(D\) be the original regular direction, with unique highest
> weight \(\mu\), and let \(S\) be the set of generating weights.
> Put \(Z=\sum_{\nu\in S}\nu^\sharp\). Transitivity gives all the
> generators the same value at \(Z\). Each positive root \(\alpha\)
> has \(\alpha(Z)\geq0\), with strict inequality precisely when it
> is active somewhere. In particular the first non-zero lowering
> strictly decreases the value at \(Z\), and no subsequent lowering
> increases it. Thus \(Z\) exposes exactly \(S\), a proper face.
>
> If all active sets agree, move from \(D\) in direction \(-Z\)
> until the first root wall. This occurs at
> \[
>     s=\min_{\alpha(Z)>0}\alpha(D)/\alpha(Z).
> \]
> At \(D-sZ\) the generating values have unchanged differences,
> and the lowering words cannot increase the value. The maximising
> space therefore lies in the original summand. It contains the
> generating line and its non-zero lowering at a root attaining
> the minimum. This contradicts red:face.
>
> Otherwise choose a root \(\alpha\) inactive at \(\mu\) and active
> elsewhere, using equality of the cardinalities. For
> \(\nu\in S\setminus\{\mu\}\) put
> \[
>       p_\nu=(\nu-\mu)/(\mu(D)-\nu(D)).
> \]
> These covectors are distinct since a ray from \(\mu\) meets
> the sphere again at most once. Their maximum at \(\alpha^\sharp\)
> is positive. A small generic perturbation \(H\) of \(\alpha^\sharp\)
> gives a unique maximiser \(\nu\) at which \(\alpha\) is active.
> For \(m=p_\nu(H)\), precisely \(\mu,\nu\) maximise \(H+mD\)
> on \(S\). Add a sufficiently small positive multiple of \(H+mD\)
> to \(Z\) to expose this pair among all weights.
>
> The two lines commute by red:face. Lower the first by a root
> active only on that side of the pair. This gives an independent
> second vector still commuting with the other line. Interchanging
> the roles gives the reverse construction. Join any two distinct
> summands admitting such commuting triples in both directions.
> The graph is invariant by definition and has an edge. Now conclude
> by red:graph as in the paper.

The non-emptiness of the common active set uses red:compact and
red:orbit. In Lean the argument is in [Barycentre](QINilpotent/PaperII/Span/Barycentre.lean),
[Single](QINilpotent/PaperII/Span/Single.lean),
[TwoPeaks](QINilpotent/PaperII/Span/TwoPeaks.lean) and
[Conclusion](QINilpotent/PaperII/Span/Conclusion.lean).

<a id="ii-an-adapted-euclidean-metric"></a>

## Paper II §6, mult:metric

An optional simplification of the proof. The statement is unchanged.
The Plücker vector and the minimisation have the same roles as in the
draft. A midpoint inequality suffices in place of the Riemannian
distance estimates and the penalised functional.

> Start with any Euclidean metric. Evaluate tensor words by right-nested
> brackets, up to the step of the algebra. Take the kernel on the direct
> sum and let \(p\) be a volume element of this kernel. Its line determines
> the kernel, since a vector belongs to the kernel precisely when wedging
> it with \(p\) gives zero. Preserving the kernel means that the
> substitution on generators descends to an endomorphism respecting
> brackets with generators, hence all brackets by Jacobi. For an
> invertible substitution this endomorphism is onto by generation.
> Thus the line stabiliser is \(\mathcal A\). Denote the representation
> on the exterior power by \(\rho\). It respects transposes.
>
> Minimise \(F(g)=\|\rho(g)p\|\) subject to \(|\det g|=1\).
> For each \(A\in\mathcal A\) normalised to absolute determinant one,
> choose between \(A\) and \(A^{-1}\) so that \(F(gA)\le F(g)\) for
> all \(g\). Put \(B=gAg^{-1}\) and
> \(h=(B^{\mathsf T}B)^{1/4}g\). Then
> \[
>   |hx|^2\le |gx|\,|gAx|,\qquad
>   F(h)^2\le F(g)F(gA).
> \]
> Both are Cauchy–Schwarz, first on the horizontal space and then
> in the representation.
>
> Suppose no minimum exists. On successive non-empty sublevel sets
> tending to the infimum, choose a matrix \(g_n\) of smallest operator
> norm. These norms tend to infinity by compactness. Put
> \(t_n=\|g_n\|^{-1}\). Among all limits \(X=\lim t_n a_n\) along
> subsequences with \(a_n\) in the corresponding sublevel sets,
> choose one with largest kernel dimension. Such limits exist by
> taking \(a_n=g_n\), and they are singular of norm at least one.
> The first inequality above bounds \(t_n h_n\) for the midpoints
> formed with \(a_n\) in place of \(g\). The second keeps them in
> the required sublevel sets before rescaling. Any limiting operator
> \(Y\) of these rescaled midpoints satisfies
> \[
>     |Yx|^2\le |Xx|\,|XAx|.
> \]
> Hence \(\ker X\) contains \(A^{-1}\ker X\) by maximality.
> Equality follows by dimension. As this holds for one of each inverse
> pair, the kernel is invariant under the entire group, a contradiction.
>
> Use a minimiser as the new frame. For every normalised stabiliser
> element, comparison with its inverse shows that the multiplier on
> the line has absolute value one. Write
> \(R(t)=(A^{\mathsf T}A)^t\) and \(f(t)=\|\rho(R(t))p\|\).
> Then \(f(0)=f(1/2)=\|p\|\) and
> \(f((s+t)/2)^2\le f(s)f(t)\) by Cauchy–Schwarz.
> Thus \(f\) is constant on \([0,1/2]\). For these \(t\),
> \(\langle p,\rho(R(t))p\rangle=f(t/2)^2=\|p\|^2\),
> so \(\rho(R(t))p=p\). The group law extends this to all
> real \(t\), and restoring scalars preserves the line. This gives
> the path in the identity component and transpose stability.

Lean uses a fixed ultrafilter to take the successive limits and keeps
a few duplicate tensor summands to simplify the induction on length.
See [Minimum](QINilpotent/PaperII/Adapted/Minimum.lean),
[Fixed](QINilpotent/PaperII/Adapted/Fixed.lean) and
[Relations](QINilpotent/PaperII/Adapted/Relations.lean).

<a id="ii-the-end-of-the-edge-argument"></a>

## Paper II §7, common:edge — optional last step

On a line two non-zero vectors cannot be perpendicular. For a double
lowering \(Z\), a unit short lowering \(X\) and a long lowering \(Y\)
as in the proof, move the two brackets across the Frobenius pairing.
Since \([X^{\mathsf T},Y]=0\), this gives
\[
  \langle [X,[X,Y]],[Z,Y]\rangle
  = \langle Y,[[X^{\mathsf T},[X^{\mathsf T},Z]],Y]\rangle=0 .
\]
Indeed \([X^{\mathsf T},Z]\) is perpendicular to \(X\), so the
inner double commutator is skew by polarisation. See
[Double](QINilpotent/PaperII/Edge/Double.lean).

<a id="ii-a-direct-proof-of-the-path-lemma"></a>

## Paper II §7, common:path — a shorter proof

Optional replacement for the whole proof. It avoids the explicit
model and the irreducibility argument on its exterior square. The
coroot of the path sum gives only three levels. The middle level
need never be described.

> Work backwards along the path. Write \(s\) for the squared length
> of the last root. Each sum of a terminal segment of length at least
> two is a reduced root of squared length \(s\). Its pairing with the
> first node of the segment is \(s\), and with the others zero.
> That first node has squared length \(2s\).
>
> For the last two nodes this follows from common:edge by reflecting
> the last root in its neighbour. For the induction let \(\eta\)
> be the sum already obtained, \(\beta\) its first node, and
> \(\delta\) the preceding node. Since the path has no chord,
> \((\delta,\eta)=(\delta,\beta)<0\). Thus
> \(-\delta(H_\eta)=-2\delta(H_\beta)\) is a positive even integer.
> Its product with \(-\eta(H_\delta)\) is less than four, so the two
> numbers are \(2,1\). Reflecting \(\eta\) in \(\delta\) gives
> \(\delta+\eta\), still reduced and of squared length \(s\).
> Now \(|\delta|^2=2s\) and \((\delta,\beta)=-s\), proving the claim.
>
> Put \(\epsilon=\epsilon_1\) and \(H=H_\epsilon\). We have
> \(\mu(H)=2\). The first simple root takes value two on \(H\)
> and the other nodes of \(J\) vanish there. The face is preserved
> by reflection in \(\epsilon\), since this reflection fixes an
> exposing direction. Hence the only possible levels of \(H\)
> on \(R_J\) are \(2,0,-2\). At the top we have exactly the
> highest line, since the first non-zero lowering has to use
> \(\alpha_1\). The bottom is its reflection.
>
> Choose \(0\ne x\in E\). It commutes with the middle level.
> Indeed a lowering word reaching that level starts with a lowering
> on the first wall, which commutes with \(x\) by hypothesis.
> All subsequent letters kill \(x\), hence preserve its centraliser.
> Now let \(Z\) be a unit lowering at \(\epsilon\). We have
> \([x,Zx]=0\), and applying \(Z\) gives \([x,Z^2x]=0\).
> But \(Z^2x\) spans the bottom line by the string identity.
> Thus \(x\) centralises \(R_J\). Since every lowering in \(J\)
> preserves \(R_J\), it preserves the centraliser of \(R_J\).
> That centraliser contains \(E\) and hence \(R_J\). This also
> proves properness.
>
> Finally \(Zx,Z^2x\) have losses \(\epsilon,2\epsilon\).
> Omitting any node of \(J\) loses both weight spaces, even if
> nodes outside \(J\) are added. This proves the required drop.

See
[Shape](QINilpotent/PaperII/Path/Shape.lean),
[Levels](QINilpotent/PaperII/Path/Levels.lean),
[Middle](QINilpotent/PaperII/Path/Middle.lean),
[Bottom](QINilpotent/PaperII/Path/Bottom.lean) and
[Drop](QINilpotent/PaperII/Path/Drop.lean).

<a id="ii-choose-the-complement-before-the-local-chart"></a>

## Paper II, §7, common:chart (optional shorter proof)

One can choose the linear complement before applying the local product
theorem. This dispenses with the triangular BCH factorisation.

> For each positive outside loss take the perpendicular complement
> of the kernel of restriction to \(R\) in \(\mathfrak v_\tau\).
> Their sum \(P\), together with the stabiliser algebra of \(R\),
> spans \(\mathfrak a\). Indeed the omitted operators kill \(R\).
> Thus \(\exp(P)R\) contains a neighbourhood of \(R\) in its orbit.
> Conjugation by the exposing flow acts by a scalar on each
> \(\mathfrak v_\tau\), so preserves \(P\). The flow takes every
> transverse graph into this neighbourhood for large positive time.
> Conjugating back gives the required representation.

Expanding the exponential then proves uniqueness just as in the
manuscript. See [the slice](QINilpotent/PaperII/Loss/Slice.lean),
[local product and contraction](QINilpotent/PaperII/Chart/Limit.lean)
and [global coordinates](QINilpotent/PaperII/Chart/Orbit.lean).

<a id="ii-recover-moments-on-compact-sets"></a>

## Paper II, §8, red:moment (optional proof using compact sets)

The sign and the precise magnitude of the zeroth moment are unnecessary.
The following variant uses the same signed integral identities. It avoids
the third pushforward and a blow-up at Lebesgue points.

> Fix the two balls as in the proof. Write \(J\) for the signed
> Jacobian, and \(\nu,G\) for the pushforwards of \(J,gJ\) from
> \(B_0\cap D\), restricted to \(W_0\). Project off the image of
> \(X\) *before* integrating the differentiated identity. Thus
> \(D_H\nu=0\) and, for the quotient map \(\rho\),
> \(\rho D_HG=\rho(R)\nu\). The first equation gives
> \(\nu=c_0\,dy\) and the finite type theorem gives \(G=P_0\,dy\)
> with \(P_0\) polynomial.
>
> For each positive integer \(m\), let \(S_m\) consist of those
> \(x\in B_0\cap D\cap h^{-1}(W_0)\) for which
> \[
>   d(y,x)\le m\,d(h(y),h(x))\qquad (y\in B_0).
> \]
> The distance condition is closed in \(x\). For any compact
> \(K\subset S_m\) we have \(h^{-1}(hK)\cap B_0=K\).
> Consequently a locally integrable density on \(B_0\cap D\)
> with zero pushforward in \(W_0\) vanishes almost everywhere
> on \(S_m\). Indeed, test the pushforward on the compact set
> \(hK\) and use inner regularity on the two sign sets.
>
> Discard pairs of balls for which \(S=\bigcup_m S_m\) is null.
> On the remaining pairs \(c_0\ne0\), by the preceding observation
> applied to \(J\). Put \(P=P_0/c_0\). Applied to
> \((g-P(h))J\) the same observation gives \(g=P(h)\) almost
> everywhere on \(S\). Horizontal derivatives agree almost
> everywhere on a coincidence set, by restricting to lines.
> Cancelling \(B\) therefore gives
> \(X_v=(D_HP-R)(h)\) there. Apply a linear left inverse of \(X\)
> to \(D_HP-R\) to define \(Q\). Then \(v=Q(h)\) almost everywhere
> on \(S\), and \(D_HP=X_Q+R\) everywhere. Indeed, the zero set
> of a nonzero polynomial is null, and null sets pull back to
> null sets by red:cofactor.
>
> Take countable bases of relatively compact connected domains.
> At a point satisfying red:center take the first domain with
> closure in the neighbourhood of that estimate. Its boundary
> has compact image missing the value at the centre, so a second
> domain exists and the point belongs to some \(S_m\).
> This proves the assertion.

If using this version, move the polynomial null-set fact from
red:separate to the first use above. One proof draws lines from a point
where the polynomial is nonzero and applies Fubini to \((v,t)\mapsto a+tv\).
The argument works even for analytic functions on the whole vector space.
See [Analytic](QINilpotent/PaperII/ChartPolynomial/Analytic.lean),
[System](QINilpotent/PaperII/Moments/System.lean),
[Cancellation](QINilpotent/PaperII/Moments/Cancellation.lean) and
[Branch](QINilpotent/PaperII/Moments/Branch.lean).

<a id="ii-separate-the-branches"></a>

## Paper II, §8, red:separate (optional shorter proof)

After verifying the rank condition as in the manuscript, apply red:moment.
Instead of grouping the parameters and their additive constants, one
may use two zero sets for each direction.

> Fix one pair \(P,Q\), put \(b=g-P(h)\), and let \(Y\in E_j'\).
> Take \(i\ne j\) and project to \(L_i\) by \(A\). Since
> \[
>    D_H b=X_{v-Q(h)}B,\qquad
>    D_H(Ab)V_Y=J A X_{v-Q(h)}Y=0
> \]
> on \(D\), localisation for this direction permits restriction to
> \(D\cap\{Ab=0\}\). On this set the whole horizontal derivative
> of \(Ab\) vanishes almost everywhere. Indeed on a horizontal
> line only isolated zeros can have a nonzero derivative. Cancelling
> \(B\) and restricting to \(E_i'\) gives \(v=Q(h)\) there.
> Therefore \(D_H b=0\) there. A second localisation in the same
> direction gives the divergence identity on \(D\cap\{b=0\}\).
> These directions span, so this set is admissible.
>
> Distinct pairs have distinct first polynomials by injectivity.
> Their coincidence sets overlap only on null sets, by the
> polynomial null-set assertion and red:cofactor. Delete all
> overlaps, which preserves admissibility.

The same proof works whenever the directions \(Y\) for which some
linear \(A\) kills every \(X_zY\) but \(z\mapsto AX_z\) remains
injective span the source. See [Directions](QINilpotent/PaperII/Separation/Directions.lean),
[Rank](QINilpotent/PaperII/Separation/Rank.lean) and
[Selection](QINilpotent/PaperII/Separation/Selection.lean).

<a id="ii-extend-the-identity-from-one-branch"></a>

## Paper II, §8, red:extension (optional streamlining)

The differential identity on the initial branch is redundant. Restrict
to the coincidence set of the two locally Lipschitz maps. Their horizontal
differentials agree almost everywhere there, by the line argument used
in red:separate. Apply the chain rule to the polynomial side. See
[tangent_of_match](QINilpotent/PaperII/Flow/Chain.lean).

One can also avoid discussing total variation. Write \(m=1_D\,dx\) and
\(T=f(\operatorname{supp} m)\), a closed set. For fixed time put
\(g=\Phi^t f\). Equality on smooth tests gives
\(\int\varphi(g)J\,dm=0\) for tests supported outside \(T\). By smooth
approximation of compact indicators the same holds for
\(\varphi=1_{g(C)}\) with \(C\) compact in \(g^{-1}(T^c)\).
Injectivity of \(g\) gives \(\int_C J\,dm=0\). Inner regularity and
\(J\ne0\) almost everywhere give \(m(g^{-1}(T^c))=0\).
Thus \(\Phi^t T\subset T\), and the reverse inclusion follows at time
\(-t\). See [transfer](QINilpotent/PaperII/Flow/Support.lean).

The invocation of invariance of domain needs no change in the manuscript.
The formalisation proves it internally using the degree argument from §3.

<a id="ii-compare-the-planes-on-a-lifted-line"></a>

## Paper II, §8, red:planes (comparison along a lifted line)

Here is a variation avoiding any regularity question for the inverse of
the embedding. It also gives equality with a coset at this stage.

> Move each good rotation into the projection, writing \(\pi_k=\pi k\),
> \(A_k=\Pi k\) and replacing \(P_k\) by \(k^{-1}P_k\). Thus on the
> same image \(pf=P_k(\pi_k f)\), with \(A_k L_k=I\). Through any
> \(n\in f(H)\) take the lifted line for one good projection, denoted
> by the subscript \(0\). Along it \(P_0(\pi_0 n(t))=P_k(\pi_k n(t))\).
> Differentiation at zero gives, in every direction,
> \[
>    L_0(\pi_0 n)=L_k(\pi_k n) A_k L_0(\pi_0 n).
> \]
> Apply \(A_0\) and take determinants. Both factors are polynomials
> along any such line, so both are constant there. Continue as in the
> manuscript.

For the volume step one may keep the exterior product proof. The
alternative in [Length](QINilpotent/PaperII/Planes/Length.lean) only
uses projections onto two planes actually attained on the full-measure
set. Write \(L,L'\) for their graph maps and \(A,A'\) for the corresponding
orthogonal projections, identified isometrically with the source.
For a linear map \(R\) write \(W_R=\{v:\|Rv\|\le r\}\). The constancy
of the projected determinants gives
\[
 |W_{AL'}|=|W_{AL}|=|W_L|\le |W_{A'L}|=|W_{A'L'}|=|W_{L'}|.
\]
All volumes are finite. Since \(W_{L'}\subset W_{AL'}\), strict loss
of length for even one vector would give a non-empty open difference
for an intermediate radius. Thus the planes agree.

The common graph map is constant by continuity. Its lifted flows are
right multiplications by horizontal exponentials. Hence the image
contains the entire coset through \(f(1)\). Applying the relative
openness argument of red:extension to this closed invariant coset gives
equality. See [Comparison](QINilpotent/PaperII/Planes/Comparison.lean)
and [Coset](QINilpotent/PaperII/Planes/Coset.lean).

<a id="ii-retain-one-branch-at-each-step"></a>

## Paper II, §8, red:rows (optional shorter ending)

Only one polynomial branch of positive measure is needed. After each
row keep one positive piece of the countable splitting. The remaining
rows have their original hypotheses on this piece. For generic
transversality one can work in the Lie algebra at any prescribed
centre and apply Fubini there. See [Density](QINilpotent/PaperII/Generic/Density.lean).

After comparing the rays of two good leaves, the final two paragraphs
of the proof can be replaced by the following.

> Write \(T\) for the common image plane. For every \(z\in H_E\)
> we have
> \[
>       pF(az)-pF(a)\in T
> \]
> on all good leaves, hence for every \(a\) by continuity. Taking
> horizontal derivatives at any Pansu point gives \(A(a)E\subset T\).
> At the normalising point the first block is the identity. Thus
> \(E\subset T\), and equality follows since both planes have the same
> dimension. Almost every first block therefore preserves \(E\).
> This contradicts Proposition~\ref{red:minimal}, since \(E\ne0\)
> and a non-zero lowering operator moves a vector of \(E\) into a
> different weight space by \eqref{red:norm}.

The existence of such an operator follows from red:compact and the
active-root argument in §5. Alternatively, the identity being in the
essential range suffices once the almost-everywhere inclusion has
been established. The checked proof uses the actual normalising
point. See [Common](QINilpotent/PaperII/RowLeaves/Common.lean) and
[Criterion](QINilpotent/PaperII/RowLeaves/Criterion.lean).

<a id="ii-flux-along-inverse-lines"></a>

## Paper II §9, flux:div, a shorter argument using inverse lines

This is a proof simplification. The statement of the lemma is unchanged.
The full area formula for the mixed map, displayed as flux:area, may
be omitted if one proves the particular signed integral used in the
last paragraph as follows. Keep the definition of the count. One can
also state the criterion using the density of the signed pushforward,
which is all the holomorphic argument needs.

* Work with pairs of open sets \(U,W\), with \(U\) relatively compact,
  \(W\) connected and \(W\cap h(\partial U)=\varnothing\).
  The zeroth moment of §8, applied to the full group, gives a constant
  density for \(h_*(1_U J\,dx)\) on \(W\). A centre \(x\in U\) with
  \(h(x)\in W\) and a one-centre lower bound on \(U\) is the only
  preimage of \(h(x)\) in \(U\). At any regular such centre the
  density equals \(\operatorname{sgn}J(x)\). To see this, rescale
  about \(x,h(x)\) and test with a fixed smooth probability density.
  On the rescaled window all contributing points stay in a fixed ball,
  by the lower bound. Keep a smooth cut-off equal to one there and
  on the inverse image of the test support under the tangent map.
  Its support eventually lies in the rescaled window. The comparison
  of §3, with this cut-off retained on the approximating side, identifies
  the resulting integral with the one for the tangent automorphism.
  Source and target have the same dilation factor. This is
  [LocalDegree.identify](QINilpotent/PaperII/LocalDegree/Sign.lean).
  Compact patches of such centres belonging to a single pair \(U,W\)
  satisfy \(h^{-1}(h(K))\cap U=K\). Restriction to \(h(K)\) and
  countable disjoint exhaustion give the area formula for \(h\) with
  bounded Borel weights. Almost every fibre in a compact set is finite
  since it avoids the exceptional set and consists of isolated points.

* Fix \(Y\ne0\) and a smooth compactly supported real test \(\psi\).
  Choose a continuous horizontal coordinate \(\tau\) increasing at unit
  speed on the lines \(y\exp(sY)\). Integrate their base points \(y\)
  over \(0\le\tau(y)\le1\). Tonelli and right invariance give
  \[
    \int_{0\le\tau(y)\le1}\int_{\mathbb R}
      b(y\exp(sY))\,ds\,dy=\int_H b(y)\,dy
  \]
  for every non-negative Borel \(b\). Exceptional source sets of
  measure zero are missed for almost every base point and level.
  Indeed, on a small ball of radius \(r\), the set of possible levels
  has length \(O(r)\) and the set of base points over a bounded
  parameter interval lies in \(O(1/r)\) balls of radius \(O(r)\).
  Cover by balls, then exhaust the parameter interval. See
  [Swept.avoid](QINilpotent/PaperII/Swept/Exceptional.lean).

* Split the regular set into compact patches \(K\) as above, this
  time taking the speed \(d\) bounded and of fixed sign \(\sigma\).
  For \(\sigma\ne0\) refine them so that the mixed map is injective.
  This is possible by isolation in the mixed fibre, using the
  first-order estimate below. On the closed set of parameters
  \(s\) with \(y\exp(sY)\in h(K)\), the function
  \(\psi((h|_K)^{-1}(y\exp(sY)))\) has derivative \(d\) within this
  set. Indeed all preimages in \(U\) of
  \(h(x)\exp(rY)\) are \(O(|r|)\) from \(x\) and after rescaling
  converge in the indicated direction to the inverse under the
  tangent homomorphism. The one-dimensional change of variables
  formula gives the length of the set of levels attained on this
  line as the integral of \(|d|\) along the indicated parameters.
  When \(\sigma=0\) its upper bound gives length zero without
  injectivity. See [Sheet.width](QINilpotent/PaperII/LineArea/Length.lean).

* Let \(c\) be the constant density of \(h_*(1_{D\cap U}J\,dx)\)
  on \(W\). The signed contribution \(\sigma c\) of this patch on
  the set of its attained line and level pairs has integral
  \[
    c\int_{h(K)} d((h|_K)^{-1}z)\,dz=\int_K 1_D Jd\,dx.
  \]
  Its integral in absolute value is bounded by
  \(\int_K |1_D Jd|\,dx\), so the series can be integrated termwise.
  At almost every pair the crossings are finite by compactness
  and isolation. At a positive level take the superlevel set, at a
  negative level the sublevel set. At a crossing remove a small
  closed neighbourhood inside its window. For nearby line points
  off the crossing the preimages in \(U\) are all in this neighbourhood
  and are all on the same side of the level, by the strict first-order
  estimate. Compactness and avoidance of \(h(\partial U)\) make this
  persist in a target neighbourhood of each such point. Consequently
  the removed piece contributes either zero or \(c\) to the density.
  Its jump is \(\operatorname{sgn}(t)\sigma c\). Remove simultaneous
  crossings one at a time. After subtracting the steps the count
  is constant on a punctured neighbourhood of every time, hence
  has a constant extension to the line. The original count vanishes
  at both ends. The sum of the jumps is therefore zero, as required.
  See [Covers.adjust](QINilpotent/PaperII/Jumps/Adjustment.lean)
  and [Jumps.cancellation](QINilpotent/PaperII/Jumps/Cancellation.lean).

<a id="ii-separate-the-two-sets-of-parameters"></a>

## Paper II §9, flux:separate

The following simplifications of the proof are optional. No extra
hypothesis is needed.

* Fix \(P_*\) before choosing the functional. Write \(A_z=X_z e\)
  and \(B_z=X_z f\). Polarisation gives
  \(\langle A_z,B_w\rangle=-\langle B_z,A_w\rangle\) and
  \(\langle A_z,A_w\rangle=\langle B_z,B_w\rangle\). Thus
  \(\ell_z(v)=\langle A_z,v\rangle+i\langle B_z,v\rangle\)
  satisfies \(\ell_z(B_w)=i\ell_z(A_w)\). If a nonzero \(v\)
  escapes all these tests, the real functional
  \(\langle v,\cdot\rangle\) also satisfies the equation and
  detects \(v\). This proves separation directly. Choose a
  functional avoiding the zero polynomial only for the differences
  \(P_j-P_*\) with \(j\ne *\).
* A countable family of analytic identities is at stake on any
  one disc. Outside the union of the discrete exceptional sets,
  any of the identities true at a point holds throughout the disc.
  Take the finite signed list at one such point and extend its
  moment identities. To recover the weight at zero at another
  typical point, test the two lists against
  \(\prod_{a\ne0}(t-a)\), over their combined nonzero values
  there. The product at zero is nonzero, including when the product
  is empty. This recovers the desired weight even when other
  branches coincide.
* [PlaneCR](QINilpotent/PaperII/PlaneCR/Representative.lean)
  avoids a choice of a transversal. Translate a compactly supported
  test by points of a small complex disc and pair it with the
  density. The weak equations make the pairing holomorphic.
  Apply the Cauchy formula and Fubini, then separate the tests in
  the base variable. This yields holomorphic representatives on
  almost every translated disc. If the count is constant there,
  the translated test pairing is constant and its derivatives at
  the origin vanish.

<a id="paper-ii-walls"></a>

<a id="ii-separate-finite-fibres-with-a-countable-family"></a>

## Paper II §10, Lemma mult:plane

The separation of finite fibres admits a short alternative to
the second Fubini argument. Fix a countable dense sequence of
complex linear forms \(b_j\). For any finite fibre the forms
which separate it constitute a nonempty open set. Thus one
\(b_j\) separates this fibre. The leading minor of size \(n\)
for that \(j\) is nonzero and for every \(j\) all larger minors
vanish. Consequently the largest size of a nonzero leading minor,
taken over **all** \(j\), is the fibre cardinality. The empty
determinant is one. All these countably many tests are constant
almost everywhere on a disc as tests of vanishing. No
measurability of a set of collisions in the product of fibres
is required. The initial choice of a regular projection \(h\)
still uses Fubini. For a prescribed real form \(\xi\), take
good projections with real parts \(\eta+\xi\) and \(\eta\)
and subtract their closedness equations.

<a id="ii-detect-a-complex-plane-directly"></a>

## Paper II §10, Lemma mult:complex, separating the plane

[Phase.detect](QINilpotent/PaperII/Phase/Coordinates.lean) gives
a shorter alternative to the auxiliary free Lie algebra, its
bihomogeneous ideal and the complex group factorisation. It
constructs just the coordinates needed to separate the points
of the given plane.

Write \(\rho=\pm i\) according to its measurable sign and
\(\partial h=h_t-\rho h_s\). Call a locally Lipschitz complex
function positive when \(\partial h=0\) almost everywhere and
negative when its conjugate is positive. Say that a function
is detected when its value is determined by finitely many
positive functions. Negative functions are detected too, and
sums and products preserve detection.

For two negative functions \(p,q\) the form \(p\,dq\) has a
locally Lipschitz primitive \(k\), necessarily negative.
Indeed the weak curl is \(dp\wedge dq=0\), by the product rule
and cofactor divergence in the plane. Smooth the form, take
primitives vanishing at zero and pass to a common pointwise
limit using the uniform Lipschitz bounds on compact balls.
Freezing the coefficient at \(x\) gives
\[
 |k(y)-k(x)-p(x)(q(y)-q(x))|\leq C |y-x|^2
\]
locally. For the smooth primitives subtract \(p(x)\) times
the smoothed \(q\). If the smoothing radius is at most \(|y-x|\)
the remaining derivative on the segment is bounded by
\(2\operatorname{Lip}(p)\operatorname{Lip}(q)|y-x|\).
This proves the assertion at every differentiability point of
\(q\). See [Primitive.primitive](QINilpotent/PaperII/Primitive/Conclusion.lean).

Induct on the degree of a smooth real homogeneous function in
logarithmic coordinates, pulled back by \(f\) and denoted by \(h\).
For every negative \(p\) we claim there is a detected locally
Lipschitz \(g\) with \(\partial g=p\,\partial h\). This implies
detection of \(h\) by taking \(p=1\), since \(h-g\) is then
positive. Negative degrees give zero. In a horizontal basis
write \(dh=\sum h_j\,db_j\) with \(h_j\) of degree one less
and \(b_j=\xi_j(u)\). Each \(b_j\) is a positive function plus
a negative function \(q_j\), by taking the half-sum of
\(\xi_j(u)-i\xi_j(Ju)\) and its conjugate.
Take \(dk_j=p\,dq_j\). By induction there are detected \(l_j\)
with \(\partial l_j=k_j\partial h_j\), and the \(h_j\) themselves
are detected. Now
\[
  g=\sum_j(h_j k_j-l_j)
\]
has precisely the required defect. This proves the claim.

The layer coordinates of the logarithm determine \(f\).
Adjoining all the positive functions used to detect them to
\(u\) gives an injective locally Lipschitz map with complex
structure \(J\oplus i\) and the original sign. Apply mult:plane
and project to the first factor, then use mult:leaf as in the
manuscript. This proof needs no uniform bound on the number of
adjoined coordinates across the planes.

The final paragraphs can be shortened too. After smoothing, the
bounded entire functions \(z\mapsto h(z+t)-h(z)\) are constant
for each fixed \(t\), and the identities persist in the limit.
Continuity extends straightness from almost all translates to
all. To compare slopes, the rescaled points
\(\delta_r(g)\exp(v)\) and \(\delta_r(h)\exp(v)\) both tend
to \(\exp(v)\) as \(r\downarrow0\). Thus the Lipschitz bound
makes the slopes equal. This uses only the little-oh estimate,
so the explicit rate in mult:sublinear is optional.

<a id="ii-the-conjugate-on-the-highest-plane"></a>

## Paper II §10, Theorem mult:multiple

The proof of [Quarter.dichotomy](QINilpotent/PaperII/Quarter/Sign.lean)
only needs the conjugate on the highest plane. For \(a\in\mathcal A\),
\(aa^*\) belongs to the identity component by polar decomposition,
so commutes with the extended skew complex structure \(J\).
Hence \(a^{-1}Ja\) is skew. It too commutes with the identity
component, so preserves the highest plane. On that plane the
skew operators have dimension one. Squaring shows that the
restriction is \(J_E\) or \(-J_E\). Apply this to \(a=A(g)b\)
for each fixed transport \(b\). This removes the calculation of
the full commutant and the need to exhibit a nonzero neutral
generator separately.

<a id="ii-read-membership-from-the-smaller-differential"></a>

## Paper II §11, mult:membership

The larger plane may be detected by the smaller differential. Test whether
some principal group element followed by projection to the representative
is injective on the smaller frame. This is open in the frame. The adjoint of
a representative works on the correct orbit, and the rank gap excludes all
others. Thus one needs no measurable choice of the larger plane on a leaf.

The common first projection at infinity needs just one nonzero top minor
on a set of positive measure. If all vanished, the approximating inverse
coordinates of mult:leaf would have zero determinant almost everywhere.
Their determinants tend weakly to the determinant of the identity, which
is impossible. The same proof works with a common ultrafilter for all
translates. Vanishing of a minor on a dense set of translates passes to
every translate by weak continuity, and then to every attained block by
rescaling at the origin. This also removes the need to choose a common
point of full validity for countably many planes.

<a id="ii-local-density-and-projection"></a>

## Paper II §11, mult:projection

There are three possible simplifications.

* In the local density argument, normalise the pulled-back bumps by their
  source integrals. These are bounded below by the volume of a ball of
  comparable radius, up to a fixed factor. The lower bound for displacement
  at the centre controls the support from above. Lebesgue differentiation
  thus recovers the source densities for the weighted and unweighted tests.
  Cross-multiplication cancels the bump normalisation. Apply this first to
  a countable supply of closed label balls. At a common good point take
  balls shrinking to its label. Dominated convergence on one fixed target
  test then gives a fibre of positive measure. Only countably many such
  fibres can occur.
* For each pair of frames on a good leaf, the relation defined by the
  combined minors agrees with equality of the two graph maps for almost
  every group element. Apply Fubini twice. Fix a generic group element at
  which this holds for almost every pair. A label of positive measure exists
  by countability. Choose a frame in this fibre good for almost every
  partner. Its class has positive measure and for almost every group
  element is detected almost everywhere by a single graph value. Hence
  the indicator is constant by the span argument. This dispenses with the
  finite separating list of group elements.
* The identity block is attained after normalisation. By mult:membership
  the distinguished orbit is then preserved. For a putative complex
  rank-one element and a fixed outside projection \(k\), take the closure
  in the input frame and use \(k^{-1}R\). Its projected graph is zero.
  Both real components of the output vector therefore belong to
  \(k^{-1}L^\perp\) for every \(k\), impossible by irreducibility when
  \(L\ne0\). One only needs the graph hypothesis on this orbit.

<a id="ii-a-common-test-on-a-wall"></a>

## Paper II §11, mult:wall

The two contradictions can use just one observation. For nonzero lowerings
\(X,Y\) at \(\alpha,\beta\), with \(\beta\) active, suppose that \(Z\)
lowers by \(\alpha+\beta\) and
\([X^*,Z]x=cYx\), where \(x\) is a nonzero highest vector and \(c>0\).
Evaluation is injective at \(\beta\). Hence
\(\langle Z,[X,Y]\rangle=c\|Y\|_{\rm Frob}^2>0\).
In the first case take \(Y=X\), normalised by the string convention,
and \(Zx=X^2x\). The raising formula gives \(c=2(q-1)>0\), impossible.
In the second case the two evaluations give positive pairings with opposite
brackets. No separate polarisation calculation is needed and the witness
root vector can have any nonzero norm.

<a id="ii-a-real-proof-of-the-stabiliser-step"></a>

## Paper II §11, mult:proper and mult:path

The following is a real proof of the compact stabiliser step. It is an
alternative to the complexification and absolute irreducibility argument.
It proves the fixed-vector condition for the full compact stabiliser of
the wall. Use [the argument of red:face](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/reduction.tex#L1308)
starting from the fixed class. The statement of red:face requires every
independent pair on the face to have non-zero bracket. Only the existence
of the class is used at [this step](QINilpotent/PaperII/WallLine/Conclusion.lean).

Write \(E=R_\alpha\), \(P\) for its orthogonal projection, \(x\) for a
unit highest vector, and \(X\) for a unit lowering. The wall weights are
\(\mu-j\alpha\), \(0\le j\le q\), with both ends lines. Thus
\[
 X^q Pv=\langle x,v\rangle X^q x,\qquad X^q x\ne0 .
\]
If the two lines commute, every lowering kills the bottom and
differentiation gives that the bottom centralises all of \(E\).
This centraliser is stable under \(X^*\). Applying \((X^*)^q\) to
\(X^q x\) returns a non-zero top vector, by taking its inner product
with \(x\). Lowering again gives \([E,E]=0\).

For an orthogonal wall stabiliser element \(k\) consider the linear map
\(\Phi(B)=\sum_j [B e_j,e_j]\) in an ambient orthonormal basis. If the
extension of \(k\) has no non-zero fixed vector on the algebra generated
by \(E\), then \(\Phi(kP)=0\), since this vector is fixed there.
The condition on fixed vectors is open. The linear continuation argument
of Paper II therefore gives \(\Phi(aP)=0\) throughout the component of
\(k\). Only the linear identity is continued.

Choose \(a\) in this component by maximising the trace pairing with the
regular direction, as in the compact representative argument. The
commutator variation preserves the wall. The variation along \(X-X^*\)
keeps the direction of \(\alpha\) positive. Thus the normaliser obtained
fixes the two extremes, and hence also \(\alpha\). In the centraliser of
the torus maximise the pairing of the transformed lowering \(Y\) with
\(X\). The first variation along \(K_{ZY}\) for arbitrary \(Z\) gives
collinearity. At \(Y=-X\) the second variation forces every \(Z\) to
be a multiple of \(X\).

If \(a\) fixes \(X\) under conjugation, set \(Q=aP\). For letters \(B\)
in the infinitesimal algebra such that \(B,B^*\) preserve \(E\) and
commute with \(Q\), one has \(\Phi(B_1\cdots B_n Q)=0\).
Indeed the skew case follows by differentiation in the component.
Induct on word length. Adjacent interchanges give shorter commutators.
For a shorter word \(W\), differentiate the congruence action on \(WQ\)
to get \(\Phi(BWQ+WQB^*)=0\). Thus replacing the leading letter by
\(B-B^*\) and moving it to the end doubles the value. One circuit
reduces to skew letters. Taking the word \(X^q\) now gives
\([aX^q x,x]=0\), the bracket of the extreme lines.

For the remaining component the root space is a line and \(aXa^{-1}=-X\).
On \(E\) the element \(a\) squares to the identity by generation from
the highest line. Only the roots \(0,\pm\alpha\) can contribute after
compression to \(E\), since weight differences are integral multiples
of the reduced root. A neutral skew element kills the top line, and its
commutator with \(X\) is both perpendicular and proportional to \(X\).
It therefore vanishes on \(E\). The compact infinitesimal action on \(E\)
is consequently spanned by \(X-X^*\). The identity component acts by
polynomials in this one operator, by the exponential series and finite
dimensionality. Conjugation by \(a\) acts on these polynomials by
transpose. Hence the original \(k\) also squares to the identity on
\(E\). In the absence of a horizontal fixed vector \(k=-I\) there, so
it fixes every bracket.

In either case a noncommuting wall gives a non-zero fixed vector for
each element. The Euler criterion supplies a common positive-degree
class. A proper exposed subface of this segment is contained in an
extreme line, so the minimal-face test gives the contradiction.

For mult:path the given proper active wall at \(\alpha\) already makes
every other single-node wall proper. A non-zero lowering at \(\alpha\)
gives a weight missed by each of them. Starting with any path to a
multiple node, discard chords and stop at the first multiple node.
The last node is reduced by common:edge if the path has positive length.
Retain the suffix beginning at the last active node. This avoids the
two-lowering argument at this point. It is still needed for a wall
equal to the whole space at the end of §12.

<a id="ii-the-dimension-columns-from-clifford-relations"></a>

## Paper II §12, mult:rotation, the dimension columns

Here is an alternative derivation in the same real parameter spaces.
It uses only the Clifford relations and the rotation formula. Write
\(U,Z\) for the short and long spaces and \([u,v]_0\) for a quarter
of the bracket. Jacobi gives
\[
 K_{uv}z=4(\langle u,v\rangle z-[v,J_z u]_0),\qquad
 [K_{uv},J_z]=J_{K_{uv}z}.
\]
Fix a unit \(u\) and orthogonal long units \(a,b\), and set
\(c=[J_a u,J_b u]_0\), \(K=K_{u,J_bu}\).
Since \([u,J_z u]_0=z\), the short rotation formula gives
\(Ku=-6J_bu\) and \(KJ_a u=-2J_cu\). On the other hand \(Ka=4c\).
Equivariance therefore gives
\[
                       J_aJ_bu=J_cu .
\]
In particular \(c\) is a unit perpendicular to \(a,b\). At this stage
it may depend on \(u\).

The line \(L(u)=\mathbb R u\oplus J_Zu\) is invariant under every
\(J_z\), by the identity just proved and the Clifford square.
Skewness gives invariance of the orthogonal complement. Thus
\(r+1\) divides \(p\) by splitting off successive lines. On the
complement the short rotation formula gives \(K=-2J_b\). Therefore
\([K,J_a]=4J_c\) gives \(J_aJ_b=J_c\) there, with the very same \(c\).
A fourth unit \(w\) perpendicular to \(a,b,c\) commutes through the
left side and anticommutes through the right. Since \(J_w\) preserves
the complement, the complement is zero.

In this last case \(p=r+1\). On \(u,J_au,J_bu,J_cu\) the product
\(J_aJ_bJ_c\) acts by \(-1\), and on the remaining \(J_z u\), for
\(z\perp a,b,c\), it acts by \(+1\). Its trace is both \(p-8\)
and zero, since \(J_w\) anticommutes with it. Hence \(p=8,r=7\).
If no fourth unit exists, either \(r=1\) or the construction of
\(c\) gives \(r=3\). This proves the two dimension columns without
an estimate on the number of independent Clifford products.

Two further uses of the classification can be treated directly.

* When \(r=3\), the triple product is \(-I\) on \(L(u)\) since
  \(a,b,c\) span \(Z\). On its complement the transported identity
  \(J_aJ_b=J_c\) gives the same sign. Hence \(J_aJ_b=J_c\)
  on the whole space.
* When \(r=7\), an endomorphism \(R\) commuting with the action
  satisfies \(Ru=su+J_z u\), since \(U=L(u)\). If \(z\ne0\),
  set \(w=z/\|z\|\) and choose a unit \(a\perp w\).
  Write \(J_wJ_a u=J_eu\) and choose a unit \(b\perp w,a,e\).
  For \(J_aJ_bu=J_cu\) we have
  \(\langle w,c\rangle=\langle e,b\rangle=0\).
  Thus \(J_aJ_bJ_c\) acts by \(-1\) on \(u\) and by \(+1\)
  on \(J_z u\). Commutation with \(R\) forces \(z=0\).
  Since \(R\) commutes with the generators and \(L(u)=U\),
  we obtain \(R=sI\). This gives both centralisers and applies
  to the volume product once its commutation is checked.

<a id="ii-the-mark-and-the-sum-of-squares"></a>

## Paper II §12, mark and sum of squares in mult:simple

The long coroot gives evenness. If the mark were two, reflection
would make the space of loss two a line. A non-zero long lowering
of a non-zero highest vector would then span this space, contradicting
the pairing obstruction already used in mult:wall.

For unit \(u,v\) and a highest vector \(x\), commuting a raising
operator twice and using the short rotation formula gives
\[
 \langle X_u^2x,X_v^2x\rangle =
 q\|x\|^2\bigl(2+2(q-2)\langle u,v\rangle^2+4\|[u,v]_0\|^2\bigr).
\]
Since \(q\ge4\), the sum of the squares applied to \(x\ne0\)
pairs positively with any one summand. This suffices for
non-vanishing without computing the norm of the whole sum.
The invariance of a sum over an orthonormal basis is a separate issue.

<a id="ii-spectrum-of-the-rotation-operator"></a>

## Paper II §12, mult:rotation, the eigenvalues

Write \(P(A)\in Z\) for the vector dual to \(z\mapsto(J_z,A)\).
The term \(J_{P(A)}\) in the formula for \(\mathcal D\) is
\(p/2\) times the orthogonal projection onto \(\mathcal J\).
If \([A,J_z]=J_{Lz}\), put
\[
 \sigma(L)=\tfrac14\sum_i J_iJ_{Le_i}.
\]
The commutator with \(J_z\) shows that \(\sigma(L)\) acts by \(L\)
on \(Z\), so \(A-\sigma(L)\) centralises \(\mathcal J\). Directly,
\[
 \mathcal D(A)=(1+r)A-4\sigma(L)+J_{P(A)},\qquad
 P(\mathcal D(A))=(3-r+p/2)P(A).
\]
The second equality is self-adjointness tested on the generators.
Together these identities give \(P(A)=0\) on the centraliser for
\(r>1\), even in the case of coincident eigenvalues. For \(r=7\)
one has \(A=\sigma(L)\), so applying \(P\) to the first formula gives
\(0=8P(A)\). This yields the last row without a separate trace test
for products of three distinct generators.

<a id="ii-connected-rotations-and-orientation"></a>

## Paper II §12, mult:rotation, connected rotations and orientation

The group assertion admits a proof by two compact maximisations.
In particular one can dispense with a basis of all Clifford products
and with the generation argument in quaternionic coordinates.

Let \(N\) be the identity component of the pointwise centraliser of
the torus in the compact group. The Lie algebra calculation gives
the entire skew normaliser on \(U\), since the elementary rotations
span the skew algebra and \(-2\mathcal D(F_{uv})\) is induced by a
neutral element. In particular every skew \(L\) on \(Z\) is available
via \(\sigma(L)\). The induced long action is unique by injectivity
of \(z\mapsto J_z\). Thus every skew element of the Clifford
centraliser on \(U\) is available with zero infinitesimal long action.

Here is the common maximisation argument. Given an orthogonal target
\(T\), choose an available rotation \(S\) maximising
\(\sum_i\langle Te_i,Se_i\rangle\) over the compact group in question.
Put \(R=S^{-1}T\). Varying on the right in a skew direction \(A\)
gives
\[
 \sum_i\langle Re_i,Ae_i\rangle=0,\qquad
 \sum_i\langle ARe_i,Ae_i\rangle\ge0.
\]
If \(R-R^{-1}\) is available, take it for \(A\) in the first equation.
The sum is half the squared Hilbert–Schmidt norm of \(R-R^{-1}\),
so \(R\) is an involution. The second inequality rules out every
non-zero available \(A\) with \(AR=-A\).

Apply this first on \(Z\) with the action of \(N\). All skew
directions are available. Two independent negative vectors would
give a forbidden plane rotation. Hence the residual long action is
the identity or a reflection. For a reflection with unit normal
\(w\), multiplying the residual short action by \(J_w\) would give
an orthogonal map \(F\) anticommuting with all generators.
This is impossible for \(r=3,7\). Indeed, for each triple at \(u\)
as above, \(Fu\) would lie in the positive eigenspace of the triple
product. For \(r=3\) this eigenspace is zero. For \(r=7\) this makes
\(Fu\) perpendicular to \(u\) and to \(J_au\) for every unit \(a\),
since one can start the triple with any such \(a\). These vectors
span \(U\).

We are left with an orthogonal map commuting with the generators.
For \(r=7\) this is a sign, and the negative sign is realised by
a half-turn generated by \(J_aJ_b\). For \(r=1,3\) repeat the
maximisation on \(U\) over the closed subgroup of \(N\) acting
trivially on \(Z\). The skew part of the residual map commutes with
the generators and is again available. If \(u\) is a negative unit,
so is \(v=J_z u\) for a long unit \(z\). They are orthogonal. Set
\[
 A=F_{uv}-\sum_i J_i F_{uv} J_i
   =\mathcal D(F_{uv})-J_{[u,v]_0}.
\]
The table and the formula for \(P\mathcal D\) put \(A\) in the
skew centraliser. Since the negative space is Clifford invariant,
\(AR=-A\). Yet \(\langle Au,v\rangle=1+\|[u,v]_0\|^2\), a
contradiction. This proves the required realisation.

The determinant of each connected neutral action is one by
compactness and connectedness. In the complex case take a maximal
real subspace \(E\) with \(E\perp JE\). Any non-zero vector
perpendicular to both would enlarge \(E\), so \(JE=E^\perp\).
Reflection in \(E\) reverses \(J\) and has determinant
\((-1)^{p/2}\). Its product with any antiunitary action is unitary.
This proves the orientation formula and also excludes an
antiunitary action from the connected neutral image by its sign
on the long line.

<a id="ii-treat-the-two-boundary-terms-together"></a>

## Paper II §12, mult:neutral, a common argument for the two bracket terms

In the paragraph after the statement, order a homogeneous positive eigenbasis by increasing Carnot degree. A bracket of a positive basis vector with a neutral vector is positive and has components only in larger degrees. All the positive vectors in those degrees remain among the arguments. The same holds for a bracket of two positive vectors, now in degrees strictly greater than both. Alternation kills each such term. The remaining boundary is the neutral boundary multiplied by `(-1)^s`. This replaces the trace calculation and proves the same statement. See [Order](QINilpotent/PaperII/Neutral/Order.lean), [Triangular](QINilpotent/PaperII/Neutral/Triangular.lean) and [Intertwine](QINilpotent/PaperII/Neutral/Intertwine.lean).

Ordering by Carnot degree here uses preservation of the grading. For
[the remark in §15](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/split.tex#L986) on an arbitrary
diagonalisable derivation, take an eigenbasis adapted to the lower central
filtration instead. Each filtration term is invariant. A bracket of elements
at indices \(i,j\ge1\) lies at index at least \(i+j\), so the same
alternation argument applies.


For the class criterion in the same lemma, the three equations for a representative (weight, maximality and invariance) hold modulo boundaries. The [homogeneous component](QINilpotent/PaperII/WallSpectrum/Component.lean) argument avoids choosing an invariant cycle. To see the upper bound after applying a root operator on the wall, project the canonical chain of the raised class by the exposing limit. If this class survives, [its canonical chain is supported on the wall](QINilpotent/PaperII/WallSpectrum/Support.lean) and still has its raised weight, contradicting maximality. This is a way of spelling out the existing proof.

<a id="ii-a-discrete-final-cut"></a>

## Paper II §12, mult:simple, the last cut

[turn_exists](QINilpotent/PaperII/LastCut/Turn.lean) and [Last.square](QINilpotent/PaperII/LastCut/Complex.lean) give a discrete replacement for the infinitesimal generator in the manuscript. A unit long parameter defines a quarter-turn on the short space. Lift this one transformation through mult:rotation. Its square acts on a wall word of loss \(k\) by \((-1)^k\). The odd loss on the last neutral space gives a complex structure, which is conjugated by the long sign. This works even before proving that the space is non-zero.

One can also postpone \(n_0\ge2\) until after the parity calculation. The second cut makes sense at \(n_0=1\). Horizontal negation has determinant \((-1)^{N_+}\) on the first positive part and determinant one on the even-dimensional neutral summand. Hence the second positive volume has even weight. If \(n_0=1\), this second positive part is the highest line of weight one, a contradiction. See [Last.even_after](QINilpotent/PaperII/LastCut/Parity.lean) and [Last.pos](QINilpotent/PaperII/LastCut/Height.lean). This avoids a separate dimension computation at loss one.

<a id="ii-the-final-two-alternatives"></a>

## Paper II §12, mult:simple, the two alternatives

When a simple wall is all of \(V\), choose the torus element with value zero on its root and one on all other simple roots. It acts by a scalar on the wall, hence on \(V\). Its adjoint action vanishes. This immediately excludes any other simple root, as checked by [unique_node](QINilpotent/PaperII/SimpleRoots/Single.lean).

The [real semisimplicity proof](QINilpotent/PaperII/DerivedSplit/Semisimple.lean) suffices for the stated split real alternative. Orthogonal projection onto an abelian ideal shows it is central. Perfection and the trace pairing then force it to vanish. The proof uses the invariant-form criterion in Mathlib to obtain semisimplicity. [cartan](QINilpotent/PaperII/DerivedSplit/Cartan.lean) verifies self-normalisation directly. Semisimplicity over the complex numbers is not a premise here.

<a id="paper-ii-diagrams"></a>

<a id="ii-reflect-strings-with-finite-powers"></a>

## Paper II §13, split:root, string symmetry

One can replace the three exponentials by finite powers. If \(x\) has weight \(b\) and \(F^p x=0\) for \(0\le p\le b\), the commutator formula gives \(F^{p+1}Ex=0\). Induct on the nilpotence index of \(E\) on \(x\), using \(p+1\le b+2\), to see \(Ex=0\). Now \(E F^p x=p(b-p+1)F^{p-1}x\) gives \(x=0\) by descent on \(p\). Apply this in both directions to the string and its reverse. [The proof](QINilpotent/PaperII/SerreStrings/Injective.lean) needs only characteristic zero. This supplies an alternative to the Weyl operator calculation in the manuscript.

The finite box argument in [Discrete](QINilpotent/PaperII/SerreRoots/Discrete.lean) uses independence of the pairs of ordinary degree and weight. Independence of the projected weights alone would exclude some of the cases with zero extra cost.

<a id="ii-the-graph-proof-of-the-presentation"></a>

## Paper II §13, split:root, finite presentation

The [graph argument](QINilpotent/PaperII/Chevalley/Extension.lean) gives a self-contained replacement for the appeal to the finite Serre presentation. In the product of the original algebra with the endomorphisms of a single finite layer, generate a Lie algebra by the paired simple generators. It has a triangular decomposition by the simple commutators. The first projection is injective on the torus. Were there a non-zero homogeneous kernel element of positive multidegree, choose a simple coroot with positive label on it. Commuting with the opposite generator lowers the height and stays in the kernel. A non-zero vector of positive label cannot be lowest in a finite-dimensional representation. Reverse the signs for the negative degrees. The projected components have distinct joint weights, so the projection is injective on the whole graph. This proof also handles layers on which some simple factors act trivially.

<a id="split-root"></a>

## Paper II §13, split:root, highest weight convention

State explicitly that the labels of the highest weight are non-negative integers, so the new column consists of non-positive integers. This is automatic for the finite-dimensional modules in the applications. The case of an abstract irreducible highest weight module requires either this convention or a dimension hypothesis. With the integral labels the proof in [String](QINilpotent/PaperII/SerreHighest/String.lean) needs no finite dimension assumption on the module. The first vector beyond a string is highest for every raising, and the module it generates misses the original highest space by weight separation. [Lengths](QINilpotent/PaperII/SerreQuotient/Lengths.lean) spells out the mixed products in both orders. The label and the new row coefficient play different roles.

Here is a diagnostic example for the formulation. For
\(\mathfrak{sl}_2\) take the algebraic direct sum with basis
\(w_j\), \(j\geq0\), on which
\[
  Fw_j=w_{j+1},\qquad Hw_j=(1/2-2j)w_j,\qquad
  Ew_j=j(3/2-j)w_{j-1}\quad(j>0),\qquad Ew_0=0 .
\]
Subtraction gives \([E,F]w_j=(1/2-2j)w_j\), and the other two
relations follow from the shifts of the weights. This module is
irreducible. From any non-zero finite sum repeated application of
\(E\) reaches a non-zero multiple of \(w_0\), and \(F\) then
generates the whole space. Give it zero bracket and place it in
degree one. With \(m_1=1\) and \(\mu=\alpha_1/4\) the displayed
relation on \(x=w_0\) holds and
\(a=|\alpha_1|^2/2>|\mu|^2\). But \(A_{10}=-1/2\), so the exponent
in the proposed Serre relation is not even an integer. In the
manuscript it suffices to replace “an irreducible” by “a finite-dimensional
irreducible” in the [opening paragraph](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/split.tex#L16).

<a id="ii-injectivity-in-the-two-orthogonal-models"></a>

## Paper II §13, split:layers, two uniform arguments

For concrete simple matrices at all nodes one can avoid the list of non-zero weights in proving injectivity there. The kernel of evaluation descends all the way along a string to its reflection. This holds even for the extra simple pair. At a positive-norm degree induction reaches a simple vector, whose image is non-zero. At a null degree every simple neighbour has positive norm. Thus the kernel in a fixed layer is central. See [Descent](QINilpotent/PaperII/SerreEvaluation/Descent.lean) and [Central](QINilpotent/PaperII/SerreEvaluation/Central.lean).

To streamline the last cocycle calculation, only classify its restriction to degrees \(1,n-1\). If the two parts agree, use the trace pairing and simplicity of the odd part. For opposite parts write the pairing as \(T(Fx,y)\), where \(F:P\to\mathfrak k\) intertwines the action. Either \(F=0\) or \(F\) is injective. In either case \([Fx,y]=[x,Fy]\) for \(x,y\in P\), as both map to \([Fx,Fy]\). Extend the mixed pairing symmetrically, making it zero on equal parts. The displayed identity gives its invariance on three odd arguments. See [Crossing.inv](QINilpotent/PaperII/PeriodicModel/Crossing.lean). Jacobi now gives the factor \(i\) at degrees \(i,n-i\) by induction on words, see [TraceTest.identity](QINilpotent/PaperII/LayerCocycle/Identity.lean). This avoids having to classify the individual even constituents at dimension four or rescale the bracket at dimension three.

<a id="ii-separate-fixed-vectors-by-invariant-functionals"></a>

## Paper II §13, split:layers, invariant projection

For the specific application one can prove separation of fixed vectors by invariant functionals directly. The radical of the trace form on the actual image is an ideal. It cannot contain a non-zero simple coroot because the trace of its square is a sum of squares of integers. The finite presentation argument therefore kills the radical. Form the Casimir with respect to that trace form. Its trace is the dimension of the image, so that whenever the action is non-trivial, the Fitting projection onto its generalised zero eigenspace has proper image. This projection fixes the original fixed vector. Its image is again spanned by integral weight vectors for each coroot. Induct on dimension and pull back the resulting functional. See [Chevalley.separate](QINilpotent/PaperII/TraceCasimir/Separate.lean).

<a id="ii-normalise-the-additional-pair"></a>

## Paper II §13, split:layers, normalisation of the extra pair

The weight list in the manuscript can be bypassed in the alternating-layer argument by adding a lowering operator also at the new node. Take the functional dual to the highest line which kills every non-empty lowering word, and represent it by \(y\) under the invariant trace pairing. Then \(y\) has opposite weight and is killed by the old lowerings. Thus \(h=[x,y]\) is toral. Write \([h,x]=c x\) and \([h,F_i]=e_i F_i\). Applying \(\mathrm{ad}\,y\) to \((\mathrm{ad}\,x)^{m_i+1}F_i=0\) gives \(e_i=-m_i c/2\) if the preceding term is non-zero. At a marked node, pairing \(h\) with \([F_i,E_i]\) shows \(e_i\ne0\). Rescale \(y\) by \(2/c\). This gives all the simple commutators used for the injectivity argument. Each step is checked in [ExtraPair](QINilpotent/PaperII/ExtraPair/Normal.lean).

<a id="ii-elementary-irreducibility-for-the-trace-free-module"></a>

## Paper II §13, elementary irreducibility in split:layers

The trace-free self-adjoint module can be handled without a classification theorem. Write \(R_{ij}=E_{ij}-\sigma E_{ji}\), \(S_{ij}=E_{ij}+\sigma E_{ji}\) and \(D_{ij}=E_{ii}-E_{jj}\), where \(\sigma\) is the product of the two signs of the diagonal form. On a self-adjoint matrix \(X\) the operator \(((\mathrm{ad}\,R_{ij})^4+\sigma(\mathrm{ad}\,R_{ij})^2)/6\) gives \((X_{ii}-X_{jj})D_{ij}+2X_{ij}S_{ij}\). If the diagonal difference is non-zero, use the same operator with a third index in place of \(j\) to isolate a diagonal difference. If all diagonals agree, a non-zero off-diagonal entry gives \(S_{ij}\) itself, hence \(D_{ij}\) by a bracket. One difference generates the entire module. For the natural representation the product of two elementary rotations on successive pairs of three different coordinates is a matrix unit. See [Isolate](QINilpotent/PaperII/SymmetricModel/Isolate.lean), [Difference](QINilpotent/PaperII/SymmetricModel/Difference.lean) and [Natural](QINilpotent/PaperII/VectorModel/Natural.lean).

<a id="ii-real-irreducibility-in-low-dimension"></a>

## Paper II §13 after split:layers, real irreducibility

A short direct argument includes the four-dimensional case. Write \(a\wedge b\) for the operator \(v\mapsto (a,v)b-(b,v)a\). If a real ideal contains \(X\) then it contains \([X,a\wedge Xa]=a\wedge X^2a\). For \(a\) null, bracketing the latter with \(a\wedge b\) and subtracting a multiple of \(a\wedge X^2a\) gives \(-(Xa,Xa)a\wedge b\). Take every \(a=e_t\pm e_i\) with \(t\) the negative coordinate. A proper ideal cannot contain \(a\wedge e_i\) since any elementary rotation generates the full ideal. Therefore \(Xa\) is null and orthogonal to \(a\). In particular all its components outside the coordinate plane vanish. The two signs imply \(X_{jt}=X_{ji}=0\) whenever \(j\) is outside the plane. Varying \(i\) gives \(X=0\). See [Detect](QINilpotent/PaperII/OrthogonalAdjoint/Detect.lean) and [Simple](QINilpotent/PaperII/OrthogonalAdjoint/Simple.lean).

<a id="ii-a-pointwise-laplacian-and-the-fixed-line"></a>

## Paper II §14, split:euler, pointwise Laplacian and the fixed line

Identify \(P\otimes\Lambda^k U\) with alternating maps \(f:U^k\to P\). On a tuple \(v\), the mixed term for slot \(j\) is the sum of \([X_{v_j}^{\mathsf T},X_{e_i}]f(v[j:=e_i])\). Infinitesimal equivariance allows the skew summand to be evaluated on the arguments. In slot \(j\) this gives \(2(p_0-1)f(v)\), in each other slot it gives a transposition and hence \(-2f(v)\). To deduce exactness, restrict the Laplacian to cycles. There it is the composite of the formal adjoint followed by the boundary, so it has image in boundaries. The pointwise inner product in \(P\) proves injectivity, and finite dimension gives surjectivity on cycles. See [Identity](QINilpotent/PaperII/Koszul/Identity.lean) and [Exact](QINilpotent/PaperII/Koszul/Exact.lean).

For a fixed line of bidegree \(d\) it suffices to look along the multiples of \(d\). Write \(G\) for the Euler series after removing this line. If every positive multiple had zero coefficient in the full product, we would have \(G_{md}=G_{(m-1)d}\) for all \(m>0\). This contradicts \(G_0=1\) and finite support. The argument works with the full chamber group before dividing out the horizontal sign. See [Difference](QINilpotent/PaperII/RankFixed/Difference.lean) and [Positive](QINilpotent/PaperII/RankFixed/Positive.lean).

<a id="ii-test-non-vanishing-of-the-cycle"></a>

## Paper II §14, split:chain, non-vanishing

There is no need to prove injectivity of the intermediate maps to see that the cycle is non-zero. Write \(F=y_{m-1}\), \(G=y_m\), so \(G=(\operatorname{ad}x)F\). Choose a covector \(\zeta\) on degree \(m+1\) non-zero on the final image. Put \(\eta=\zeta\circ\operatorname{ad}x\) on degree \(m\), and choose \(\xi\) in degree one with \(\xi(x)=1\). Extend all three by zero elsewhere. The evaluation of \(\xi\wedge\eta\wedge\zeta\) is \(\sum_i\zeta(G(e_i))^2>0\). See [Detection](QINilpotent/PaperII/ThreeChain/Detection.lean) and [Live](QINilpotent/PaperII/ThreeChain/Live.lean).

<a id="ii-identify-both-horizontal-representations"></a>

## Paper II §14, identifying the two horizontal representations

One can give both identifications by the same graph argument. Pair each word in the lowerings on the model highest vector \(p\) with the corresponding word on \(x\). The span of these pairs is stable under simultaneous lowerings and raisings. For the latter, commute the raising to the right, using the double commutator with a lowering and the action on the highest line. If \((r p,y)\) belongs to this span, then \(\langle x,y\rangle=r\). Indeed, non-empty words have smaller eigenvalue on the left and are perpendicular to \(x\) on the right. The kernel on the model side is a submodule, so irreducibility and this identity kill it. If \((0,y)\) belongs to the graph, applying arbitrary raising words shows that \(y\) is perpendicular to every lowering word on \(x\). This proves the claimed equivalence with no choice of metric on the matrix representation. See [HighestGraph](QINilpotent/PaperII/HighestGraph/Equivalence.lean).

In the quadratic case the vanishing of the second column already follows from split:chain applied to the last non-zero column if its index is at least two. This includes the possibility that the first bracket column is zero and dispenses with the separate argument excluding \(m=0\).

<a id="ii-one-four-form-for-the-quadratic-and-quartic-tests"></a>

## Paper II §14, split:q2 and split:quartic, a common proof

The four-form used in the quartic case also works in the vector case. This removes the distinction between step three and higher step, including when \(\dim U=1\). The step \(c\) in the following argument is the actual last non-zero degree.

Use the normalisation \(B(a,b)=-2\), with \(a,b\) null and \(U\) Euclidean. Write \(F_u=u\wedge b\), \(R_u=u\wedge a\) and \(H=a\wedge b\), where \(v\wedge w=w\otimes v^\flat-v\otimes w^\flat\). Thus \(Ha=2a\), \(Hb=-2b\), \(F_ua=2u\), \(R_ua=0\). When multiplying two vectors in the alternating matrix model use \([v,w]=v\wedge w\).

If retaining the transpose comparison from the draft, take \(a,b\)
orthogonal to one another and to \(U\) in the auxiliary positive metric
and give both norm \(\sqrt2\). This is the change matching
\(B(a,b)=-2\). Indeed \(F_u a=2u\) and \(R_u w=\langle u,w\rangle a\)
for \(w\in U\), so \(R_u=F_u^*\) with these lengths. Use unit multiples
of the highest vectors in the Gram comparison. Alternatively use
[the comparison by the graph of the intertwiner](QINilpotent/PaperII/HighestGraph/Equivalence.lean).

Write \(S\) for the matrix bracket on pairs of total degree \(c+1\), extended by zero. It is a cocycle by Jacobi. Let \(T\) denote the trace pairing in the model. In even omitted degree put \(Q(A,B)=\sum_i T(F_{e_i},A)T(F_{e_i},B)\). In odd omitted degree take \(Q(A,B)=T(p_-,A)T(p_-,B)\) with \(p_-\) the bottom vector, respectively \(b\) and \(b\otimes b^\flat\). These symmetric pairings kill lowering images in either argument. In each argument their coroot weights are two in even omitted degree and \(q\) in odd omitted degree. They are invariant under orthogonal changes of the transverse frame. The closed form is
\[
 \Phi(x,y,z,w)=Q(S(x,y),S(z,w))-Q(S(x,z),S(y,w))+Q(S(x,w),S(y,z)).
\]
It is homogeneous of even Carnot degree \(2(c+1)\), so the horizontal sign acts trivially. Its representing vector in homology is fixed by the chamber group and killed by all raisings. It therefore suffices to find a cycle on which \(\Phi\) is non-zero. For the quartic case the table in the manuscript does this.

For the vector case take \(u\in U\) of norm one, put \(x=a,\ y=u\) in degree one and \(r=[x,y]\) in degree two. Choose \(w\) in degree \(c-1\) and \(z\) in degree \(c\) according to
\[
\begin{array}{c|cc|cc}
 & w & z & [a,z]_{\rm mat} & [r,w]_{\rm mat}\\ \hline
 c\text{ odd}  & H & u & -R_u & 2R_u\\
 c\text{ even} & u & H & -2a & -a
\end{array}
\]
Put \(t=[x,w]\) in degree \(c\). The required cycle is
\[
 x\wedge y\wedge t\wedge z - x\wedge r\wedge w\wedge z.
\]
Indeed \(t,z\) are central, \([x,r]=0\), and \([r,w]\) vanishes by truncation. The two boundaries agree by alternation. In the matrix algebra \([a,t]=[u,w]=0\), so \([u,t]=-[r,w]\). Thus the value of \(\Phi\) on the difference is
\(-2Q([a,z]_{\rm mat},[r,w]_{\rm mat})\), non-zero in either row. The argument works unchanged for \(c=3\).

See [Cycles](QINilpotent/PaperII/Pfaffian/Cycles.lean), [Difference](QINilpotent/PaperII/Pfaffian/Difference.lean), [Vector](QINilpotent/PaperII/LightTrace/Vector.lean) and [Quartic](QINilpotent/PaperII/LightTrace/Quartic.lean). The assumptions on the pairing are discharged in [Weights](QINilpotent/PaperII/OmittedPair/Weights.lean), [Opposite](QINilpotent/PaperII/LightTrace/Opposite.lean) and [Compact](QINilpotent/PaperII/LightChanges/Compact.lean).

<a id="ii-measurable-weights-on-the-enlarged-plane"></a>

## Paper II §14, reading the enlarged plane

The following changes are optional simplifications of split:enlarged. They also specify how the measurable weights enter the proof. The result holds for \(q>4\) and \(p_0\ge2\). The first column can be dealt with at the outset by the trace test from split:one.

Retain \(B\) and the span of \(l_{uv}\) for \(u\perp v\) by orthogonal projection \(P\). The trace is perpendicular to both. For \(z\ne0\) choose a non-zero \(u\perp z\). Raising \(l_{zu}\) by \(X_z^{\mathsf T}\) gives \((q-2)|z|^2 y_u\ne0\). This proves properness and separates the parameters, without the full assertion on \(\operatorname{Sym}^2 U\). Indeed \(P\exp(X_z)l_0=0\) and \(P\exp(X_z)y_u=y_u+P l_{zu}\). Projection to \(B\) sends the translated \(x,y_u\) to \(x+y_z,y_u\). Thus equality of projected planes for \(z,z'\) forces \(P l_{z-z',u}=0\) for every \(u\). These identities follow by moving the exponential to the test vector, where its series ends after order two.

The chart and its projected image are Borel parametrisations. For a finite matrix \(L\) the orthogonal projection onto its range is Borel in \(L\). The preimage of a closed set \(K\) consists of the \(L\) admitting a matrix \(C\) with \(LC\in K\) and \(y-LCy\perp\operatorname{im}L\) for all \(y\). This projects a closed set in finite dimensions and hence is a countable union of compact sets. Apply the measurable embedding theorem to the two injective parametrisations by range projections. This justifies descent of indicators of arbitrary Borel events on the original plane.

To pass to an arbitrary constant form \(\alpha\), enumerate a dense sequence \((\beta_i)\) in the space of forms already tested with every such event. On each plane \(T\) use the first \(i\) such that the norm of the restriction of \(\alpha-\beta_i\) to \(T\) is less than \(\varepsilon\). Each part is a Borel projection event. The error in the weak identity on each part is bounded by \(\varepsilon\) times the integral there of a single integrable function, from the Lipschitz bound and the derivative of the compactly supported test function. Sum, then let \(\varepsilon\) tend to zero. This removes the need to choose continuous local bases or a partition of unity.

Finally, the common blow-down already used for graphs compares all good leaves. Its first derivative takes values almost everywhere in the plane of each fixed good leaf, by transfer of linear forms. For any two of these planes it takes values in their intersection. The non-vanishing top minor forces equality. The same degree-one transfer at each actual block gives stabilisation after normalisation, simultaneously for every translate of \(R\). This avoids a separate surjectivity argument for the leaf images.

See [Identify](QINilpotent/PaperII/Enlarged/Identify.lean), [Descent](QINilpotent/PaperII/PlaneTest/Descent.lean), [Extend](QINilpotent/PaperII/PlaneLaw/Extend.lean) and [Compare](QINilpotent/PaperII/PlaneRigidity/Compare.lean).

<a id="ii-parity-and-the-last-reduced-root"></a>

## Paper II §14, Proposition split:one

* The parity argument only needs that the string endpoint $X_u^q x$ is non-zero for every non-zero $u$ and lies on one fixed reflected line. Pair it against the endpoint at a chosen unit vector and use connectedness of the punctured parameter space for $p_0>1$.
* For $p_0=1$, $q=1$, put $y=Fx$, $a=[x,y]$, $b=[x,a]$. The first kernel is zero, so $b\ne0$ as $x,y$ span the horizontal space. If $[x,b]\ne0$ use the longer string. Otherwise apply $F$ to $[x,b]=0$. Since $Fa=0$, Jacobi gives $2[y,b]=0$ and then $[a,b]=0$. The three-chain closes directly. This also handles a non-sharp step bound.
* The remaining binary argument in [Band](QINilpotent/PaperII/Binary/Band.lean) through [Detection](QINilpotent/PaperII/Binary/Detection.lean) dispenses with the irreducible decomposition and with the auxiliary symmetric form. Write $B_{ij}=[x_i,x_j]$ and let $n$ be the greatest even integer below $q$. Under failure of the positive test the entries with even $i+j<q$ vanish by their compact sign and positive weight. Raising $B_{0,k+1}=0$ gives $B_{0k}=0$ for odd $k<n$. Lowering now gives the entire triangle $i+j\le n$, and reflection gives $2q-i-j\le n$.
* For $q\ge3$, $q\ne4$ we have $q\le n+2$ and $q+1\le 2n$. We claim $[x,B_{ij}]=0$. This holds by Jacobi for $i,j\le n$. For $i\le n<j$, induct on $j$. When $i+j\le q$, lower $B_{i,j-2}=0$ twice, expressing $B_{ij}$ through $B_{i+1,j-1}$ and $B_{i+2,j-2}$ with $i+2\le n$. When $i+j=q+1$, raise $B_{i+1,j}=0$ to use $B_{i+1,j-1}$ with $i+1\le n$. The coefficient $(i+1)(q-i)$ is non-zero. Larger sums are already zero. Skewness covers the reversed pairs and both indices greater than $n$ lie in the vanishing triangle. This places $x$ in the first kernel, a contradiction. The inequalities explain the quartic exception.

<a id="split-sign"></a>

## Paper II §15, Lemma split:sign

Suggested first sentence in [the lemma](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/split.tex#L716).

> Suppose that \(\mathfrak r\) has a non-zero homogeneous real homology
> class of positive homological degree and weight \(n\mu-\xi\), killed
> by all internal raisings.

* Specify positive homological degree, or simply require $n\ne0$ or $\xi\ne0$. All uses are in positive degree. The empty diagram with the unit in $H_0$ would otherwise enter the test without giving a growing coefficient. The conclusion needs only even loss $\xi=2\eta$, $\eta\in\mathbb N J$, once the pointwise condition on the stabiliser is imposed. Full support is used to establish that condition in applications.
* One way to organise the sign calculation is to write the top sign as $(-1)^b$ and choose $Z$ with $-\alpha(Z)=0$ or $1$ according to the signs of the simple lowering lines. On the face the shifted element $\exp(b-\mu(Z))\exp Z$ has eigenvalues $\exp k$ with $k$ a non-negative integer. The compact symmetry acts there as $(-1)^k$ on the corresponding eigenspace. Both properties pass to brackets and exterior products. The exponent in the required class is $nb-\xi(Z)$, which is even. This proves invariance also for a weight space of dimension greater than one. The Lean proof applies the rule to the canonical representatives supported on the exposed face.
* The infinitesimal test in [Infinitesimal](QINilpotent/PaperII/Higher/Infinitesimal.lean) uses derivatives of the push on chains modulo boundaries in the face. The pairing with homogeneous closed forms intertwines these derivatives with the ambient representation. [Sign](QINilpotent/PaperII/Higher/Sign.lean) also allows one to verify the equations on one-parameter groups.

<a id="ii-compare-the-marked-nodes-first"></a>

## Paper II §15, the marked nodes

With two orthogonal markings the commutativity assertion can be proved before using the presentation. Let $F,G$ be the two lowerings. Since $F^2x=G^2x=0$ and $FG=GF$, the four vectors $x,Fx,Gx,FGx$ span the face. Differentiate $[x,Fx]=[x,Gx]=0$ by $G,F$ respectively and add. This gives $[x,FGx]=0$. Stability of the centraliser of the face gives commutativity. Deleting a node loses the weight lowered at that node and the weight lowered at both nodes. In general two distinct weights lost on each deletion suffice for the dimension condition. This is [wide_of_full](QINilpotent/PaperII/MarkPair/Drop.lean).

<a id="ii-compare-the-orthogonal-vector-faces"></a>

## Paper II §15, comparison and the orthogonal vector faces

The Lean proof uses the enlarged Cartan matrix with the marked simple roots
of common half-square f. Write Q for its symmetrised quadratic form. For a
positive vector u with u₀ = 1 and Au non-negative, expanding the sum of
squares on the edges gives Q(d) ≥ f(Au)₀d₀². Equality forces dᵢ/uᵢ to
be constant across every edge. The upper bound for an occurring multidegree
is twice the largest half-square, by descent in the presentation. These
computations work before taking the quotient by the actual bracket.

For a simple path from a unique mark, let η be the sum of the path roots.
The loss at a short end or at a fork is η + ξ + η, where ξ is twice
the short end or the sum of the two new tips. Use half that loss for the
old coordinates of u. Both η + ξ and η + ξ + η occur, by successive
reflections, and both use every vertex. Thus every deletion loses at least
two dimensions, exactly what the wall argument needs. The larger loss
would be a root. Reflection in η would then make ξ a root, which is
impossible by reducedness or orthogonality of the tips. This also applies
to a path consisting of the marked vertex alone. It avoids dimension
tables and the classification of the orthogonal vector modules.

<a id="ii-path-determinants"></a>

## Paper II §15, bound the path at the first multiple bond

After [the vector-face exclusions](#ii-compare-the-orthogonal-vector-faces)
one can make the residual use of the finite Dynkin list elementary.
Scale each simple root to have square two for the following Gram-matrix
calculation only. A bond of multiplicity \(m\) then has entry
\(-\sqrt m\). Summing the vertices of a circuit gives a vector of
non-positive square, which is impossible by independence. The neighbours
of a vertex are therefore orthogonal. Projecting the vertex off their
span gives \(\sum m<4\), the sum being over incident bonds. A triple
bond is isolated in its component.

For a single mark follow the simple path from it as in the draft.
The remaining double bond is met at its short end. The symplectic
standard face ending at the other end has zero third layer, so the
path with this bond cannot be the whole active diagram. The vector
and branch exclusions leave an additional edge at one end of the
double bond. It must be simple. An extension at the short end is
possible only if that vertex is the mark, giving \(C_3\) with the
middle marking. For an extension at the long end let \(r\) be the
number of short vertices through the first end of the bond. The
successive leading determinants through the short end, the long end
and the added vertex are
\[
  r+1,\qquad 2,\qquad 3-r .
\]
Indeed the tridiagonal recurrence is \(D_j=2D_{j-1}-mD_{j-2}\)
at a bond of multiplicity \(m\), starting with \(1,2\).
Positivity leaves \(r=1\) or \(2\). The first gives the spin face
of \(B_3\), the second the standard face of \(C_3\), still to be
excluded as in the draft.

This is a determinant version of [the incident bound](QINilpotent/PaperII/MarkedPath/Incident.lean),
[the branch restriction](QINilpotent/PaperII/DoublePath/Branch.lean)
and [the length estimate](QINilpotent/PaperII/DoublePath/Length.lean).
See [the three alternatives](QINilpotent/PaperII/DoublePath/Double.lean).

<a id="ii-invariant-alternating-forms-in-the-five-rows"></a>

## Paper II §15, invariant alternating forms in split:five

There is a common proof for all five diagrams which avoids case-specific
constructions of symmetric forms. Write the lowering steps in chronological
order, with the numbering of the table. The words are \(1221\) for \(A_2\),
\(321323\) for \(B_3\), \(21322312\) for \(C_3\), and \(121121\) and
\(2111221112\) for the short and long markings of \(G_2\). Each block of
identical letters implements a simple reflection from a positive label.
The word therefore gives a non-zero vector spanning the opposite line.
The words are palindromes up to commuting the middle letters of the spin word.
An invariant alternating form is determined by the pairing of the highest line
with the opposite line, by the torus weights and cyclicity. Moving the lowering
operators across the form shows that this pairing is zero, since there are an
even number of letters and the reversed word acts in the same way.

The same argument with cyclicity disposes of a trivial summand in the third
layer of the \(C_3\) row. In layer two the opposite of the first highest weight
is reached from \(-2\epsilon_1\) by the first raising operator. Moving that
operator across the pairing kills the highest vector. The Lean argument uses
the adjoints on the orthogonal model and hence requires no choice of a
normalisation of invariant forms.

<a id="ii-the-positive-volume-and-the-raising-operators"></a>

## Paper II §15, the positive volumes

For a uniform proof that each simple raising fixes the positive volume,
restrict its flow to the positive subspace. Conjugating by the torus element
with value \(\log 2\) on this simple root doubles the parameter. The restricted
flow therefore has determinant equal to its square, and is invertible. This
also treats a simple root on the wall of the chosen cut. In the two \(G_2\)
rows the functional with simple values \((1,1)\) already works. The non-zero
internal weights are roots, and their positive halves have sums \((4,2)\)
and \((6,4)\). A strictly dominant cut sends the change of a neutral vector
under a raising into the positive space. Wedging this change with its top
exterior power gives zero. These observations avoid a genericity argument
and a separate computation of the infinitesimal trace.

<a id="paper-ii-leaves"></a>

<a id="ii-choose-one-translate-using-signed-support"></a>

## Paper II §16, short:endleaf, selecting one translate

An optional way to shorten [the last part of the proof](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/leaves.tex#L179)
uses only one signed measure on the space of values of \(b=f'h^{-1}\).
Throughout the argument \(b\) takes values in the group. If instead
one pushes forward by \(\log b\), the concluding translate for a
coordinate support point \(b_0\) is \(\exp(b_0)H\).

> Choose a compactly supported smooth \(\phi\) of integral one on \(H\).
> Push \(1_{D_0}\mathcal J\,\phi(h)\,dz\) forward by \(b\). This is a
> finite signed measure of non-zero mass, by properness and the constant
> signed image density. Take \(b_0\) in the support of its total variation.
> Every neighbourhood of \(b_0\) contains a Borel set \(U\) of non-zero
> signed measure. Restricting to \(b^{-1}U\) preserves admissibility by
> the localisation identity. The restricted signed image consequently
> has non-zero constant density. Its image under \(h\) is dense.
>
> Given \(y\in H\), choose points on these restrictions with \(h\)-values
> tending to \(y\) and \(b\)-values tending to \(b_0\). Properness gives
> a limit point with both prescribed values. Thus \(b_0H\subset f'(H)\).
> Its preimage under the embedding \(f'\) is closed and is open by
> invariance of domain. Connectedness gives equality.

The choice of a Borel subset allows for cancellation on the neighbourhood
itself. The [support argument](QINilpotent/PaperII/ShortSigned/Support.lean),
[passage to every fibre](QINilpotent/PaperII/ShortSigned/Fibre.lean)
and [openness](QINilpotent/PaperII/ShortSigned/Endleaf.lean) avoid
disintegration of the signed measure.

<a id="ii-differences"></a>

## Paper II §17, short:line, finite differences on the fibres

One can dispense with the fixed support on each plane in
[the moment argument](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/commuting-pair.tex#L126).
The following argument replaces the first two observations and the
vanishing part of the third. Retain the argument by inverse secants proving equality of the
relative derivatives at two points of a fibre with the same rows.

> Suppose the moments under consideration have a common degree bound
> \(d\), independently of the powers of the earlier rows. Take
> \(d+2\) equally spaced points on an \(e\)-line, at step \(t>0\).
> For fixed \(t\), almost every starting point gives finite fibres
> throughout and zero \((d+1)\)-st difference of each moment. One can take the countable sets
> of allowed forms to contain all rational linear combinations of a
> basis of the complex annihilator in each row. Polarisation then gives
> all products of these forms.
>
> On this finite union of fibres interpolate the indicator of any one
> tuple of row values by a polynomial in these forms. They separate the
> tuples, so the aggregate signed weight of each tuple has zero difference
> too. If it is non-zero at the first point, the same tuple occurs at
> some later point. Apply this to a fixed sequence of steps decreasing
> to zero. There are only countably many exceptional sets to discard.
>
> Properness gives a subsequence of the corresponding inverse images
> converging to a point of the original fibre with that tuple. Along
> these secants the rows are constant. Their relative \(e\)-derivatives
> therefore vanish there and hence at every point of the fibre with the
> same tuple. The triangular equations now give zero for the earlier
> parameters. On a tuple of zero aggregate weight the common multiplier
> cancels in the sum.

For the upper-coordinate step use any fixed step \(u\) in the commuting
plane and interpolate any function of the tuple in place of its
indicator. Only the return of a tuple needs \(u\) parallel to \(e\).
For each fixed \(u\) the exceptional set may depend on \(u\).
The induction on the upper weight gives a common order \(m\) of
vanishing differences for the derivative density. Indeed each term
left after cancellation is a function of the horizontal tuple times
a lower-weight monomial. Only the sum needs to be locally integrable.

To close the induction, pair the moment and its derivative density
against a compactly supported smooth test translated in the commuting
plane. For the tested moment \(F(z)\), the inhomogeneous Cauchy–Riemann
equation gives that \(\Delta_u^m F\) is entire for each \(u\).
The translated support is contained in a ball of radius \(O(1+|z|)\),
so the moment bound gives growth \(O((1+|z|)^d)\) with
\(d=Q_H+t(b)\), also for each fixed difference. Cauchy estimates give
\(\Delta_u^{m+d+1}F=0\). Whenever \(\Delta_u^{k+1}F=0\) for all \(u\),
\[
 \Delta_{2u}^k F=2^k\Delta_u^k F
\]
by factoring the step \(2u\). Iteration and growth remove each order
\(k>d\) in turn. Thus \(\Delta_u^{d+1}F=0\). Varying the test gives
the same vanishing for the moment almost everywhere, for each fixed
step. No choice of simultaneous representatives on the planes is
needed. See [the difference convention](QINilpotent/PaperII/ShortDifference/Plane.lean),
[the equation](QINilpotent/PaperII/ShortDifference/Entire.lean),
[doubling](QINilpotent/PaperII/ShortDifference/Doubling.lean) and
[the upper-coordinate argument](QINilpotent/PaperII/ShortAtoms/Readings.lean).

For the last step, interpolate in
the upper coordinates to detect each actual point, including a point in a
tuple of zero unweighted mass. At least one upper monomial has non-zero
aggregate weight on that tuple. The argument just given then applies.
This proof uses [interpolation](QINilpotent/PaperII/ShortAtoms/Difference.lean),
[return to a level](QINilpotent/PaperII/ShortAtoms/Shifts.lean),
[the secants](QINilpotent/PaperII/ShortAtoms/Jets.lean) and
[recovery](QINilpotent/PaperII/ShortAtoms/Recovery.lean).
It concerns only the conclusions needed in the induction. The original
observation on fixed support is stronger. If adopting this version,
replace the last two sentences of [the introductory description](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/introduction.tex#L313)
by “Interpolate on the finite union of fibres used in a difference.
Every tuple of non-zero aggregate mass must then recur at arbitrarily
small steps.”

<a id="ii-select-a-scalar-atom-before-the-simultaneous-level"></a>

## Paper II §18, short:face, one scalar level at a time

In [the directional selection](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/walls.tex#L55)
one may choose the scalar atom before the simultaneous level. This avoids
selecting families of atoms over the target.

> Let \(s\mapsto(e_s,\ell_s)\) be a real analytic family on a real
> vector space, where the \(e_s\) span \(R\) and \(\ell_s\) annihilates
> \(K_{e_s}\). The power sums for \(\ell_s g\) are constant almost
> everywhere by the finite type argument. For almost every \(s\) and
> almost every pair \(z,z'\) of source points, equality of these two
> scalar values implies equality for every parameter. Indeed the
> difference is analytic in the parameter. Apply Fubini.
>
> Fix such an \(s\). The fibre measures in this scalar variable coincide
> almost everywhere by interpolation. They have non-zero total mass.
> Select an atom of non-zero mass. Its inverse image in \(D_0\) has
> non-zero signed image and therefore positive source measure. We can
> choose \(z'\) in it for which the preceding implication holds for
> almost every \(z\). Thus the selected level agrees up to a null set
> with the simultaneous level through \(z'\). A second application of
> Fubini, now with \(z'\) fixed, identifies the latter with the scalar
> level through \(z'\) for almost every parameter. Localisation gives
> admissibility in the corresponding directions, which still span.

For each required pair one obtains such a family by applying a finite
product of one-parameter subgroups to the pair. Take a product maximising
the span of the resulting directions. Appending another factor and
differentiating shows that this span is invariant, hence all of \(R\).
A finite selection of initial functionals suffices by finite dimension.
See [the two Fubini arguments](QINilpotent/PaperII/ShortAtom/Generic.lean),
[selection](QINilpotent/PaperII/ShortAtom/Track.lean),
[the span](QINilpotent/PaperII/ShortSweep/Span.lean) and
[iteration](QINilpotent/PaperII/ShortSweep/Theorem.lean).

<a id="ii-discard-second"></a>

## Paper II §18, select the second coordinate modulo the unused brackets

One can use the whole second layer and keep the two selections
separate. At outside loss \(\tau\) put
\[
 D_\tau=[L_\tau^\perp,R]+[R^\perp,R^\perp],\qquad
 K_e=[V,e]+D_\tau .
\]
First select for \(g_1\) with tests \(\mathcal X e\). On the resulting
piece select for \(w_2\) with tests \(K_e\). Indeed
\(\partial_a w_2\equiv[g_1,a]\pmod {D_\tau}\). The part of \(w_1\)
outside \(L_\tau\) contributes to the first summand of \(D_\tau\), and
\([w_1,\partial_a w_1]\) to the second. Thus the second condition in
short:two becomes \([vR,R]\subset\bigcap_{e\ne0} K_e\).

In the noncommuting case use \(\ell\pi Y^{\mathsf T}\), with \(\pi\)
the face retraction. This kills \(D_\tau\). On the first summand use
\(\pi Y^{\mathsf T}L_\tau^\perp=0\) on the first layer and
\(Y^{\mathsf T}R=0\). On the second summand projection kills the
undifferentiated factor in each term. The calculation in the draft
therefore kills \([V,e]\) for the chosen \(e\) and gives the same
non-zero value on \([Yu,R]\), as required.

See [the two subspaces](QINilpotent/PaperII/ShortPair/Tests.lean),
[selection](QINilpotent/PaperII/ShortSelect/Second.lean) and
[the transposed action](QINilpotent/PaperII/ShortWall/Projection.lean).

<a id="ii-shared-walls"></a>

## Paper II §§19 and 22, sharing the list of diagrams

The proof of [short:splitform](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/multiplicity.tex#L13)
can stand as written. The next choice is editorial. The draft gives a
separate [diagram argument in §22](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/matrix-images.tex#L29).
To use the shorter route taken in Lean, isolate the geometric inputs to the
five diagrams of §15 before using the volume comparison.

* Each active node has marking one and a commuting wall by short:marks.
* In the presence of a second active node every active node can be moved
  by the chamber stabiliser. Indeed, if \(\alpha\) were fixed, the
  complementary set of nodes \(J\) would be preserved by the stabiliser.
  Its face is proper since \(\alpha\) is active. The deletion hypothesis
  holds vacuously. Since \(J\) contains the second active node, short:face
  would give an inactive node outside \(J\), whereas the only outside node
  is \(\alpha\).
* On a proper commuting face containing an active node the deletion
  hypothesis gives the full-support identity directly by short:face.

The [common list of inputs](QINilpotent/PaperII/AuditWalls/Input.lean)
has [this second proof](QINilpotent/PaperII/AuditWalls/Short.lean).
The corresponding inputs in the first proof come from mult:proper and
mult:wall. To adopt this arrangement, keep all five rows until the
relation test. In particular the two extra rows in rank three still
need the double-bond argument below. Both proofs use the preliminary
[exclusion of the symplectic standard face](QINilpotent/PaperII/SymplecticAction/Five.lean).
It uses the square of the inverse bivector in the abelian case and the
top volume of the seven-dimensional Heisenberg algebra in the two-step
case. The highest-line proof of §10 and Proposition split:volumes on
the five remaining diagrams belong to the first proof alone.

If adopting this arrangement, add to [the reading guide](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/introduction.tex#L387)
on the second route “For higher rank use the marked-diagram reduction
in §15 through the exclusion of the symplectic standard face, with the
wall estimates supplied by §§18–19. Return to §22 for the relation tests.”

<a id="paper-ii-relations"></a>

<a id="ii-chambers"></a>

## Paper II §§20–21, restriction, descent and absolute roots

The proof of global affinity only needs a consequence of the loss bound. Extend the prescribed horizontal map one degree at a time. If \(F\) already respects brackets below degree \(q\), read a pair \(x\wedge y\) of total degree \(q\) as \([Fx,Fy]\). Its value on boundaries is zero by Jacobi in the target. On cycles it is therefore precisely a homology obstruction. Once the loss test kills this obstruction the reading factors through the bracket, determining degree \(q\). [Model.next](QINilpotent/PaperII/SymbolLossLie/Extend.lean) changes just this layer, leaving the earlier ones untouched. Continue up to twice the step to check the brackets landing beyond the last layer as well. This proves [quadratic and cubic descent](QINilpotent/PaperII/SymbolLossDescent/Theorem.lean) using restricted weights. The matrix arguments can thus be run entirely over the reals.

For the full statement of short:relation one must also compare **absolute** positive systems. Enlarge the chosen split Cartan by a maximal commuting family of skew operators in its centraliser. Use the original chamber on non-zero restricted roots, and a regular choice on the imaginary roots. For each graded symmetry, first maximise the real height on the compact orbit. After this adjustment maximise the imaginary height inside the compact centraliser of the real data. The second adjustment preserves the first. The resulting representative preserves the positive systems. In particular its permutation of the simple roots preserves the loss order. This gives the full-group orbit argument without a classification of real forms. See [the restriction step](QINilpotent/PaperII/SymbolComplexIdeal/Theorem.lean), [the orbit argument](QINilpotent/PaperII/SymbolComplexRelation/Root.lean) and [the ascent to a terminal degree](QINilpotent/PaperII/SymbolComplexRelation/Theorem.lean). At each ascent the degree increases and the loss does not increase. A strict drop in loss between the two ends follows if the initial loss was not simple.

In [intro:relations](https://github.com/hydeparksa/qi-nilpotent-current/blob/bb97c54b92a83c9cea6749321f6a1b0b9a5e8959/final-paper/affinity/introduction.tex#L332),
it helps to distinguish the split torus in the derived algebra from
the one in the full algebra, which also includes central directions.

> Choose a complex Cartan containing the complexification of a maximal
> split torus of the real derived algebra. Declare a root with non-zero
> restriction positive if its restriction is positive in the chosen
> chamber. Complete this choice with a positive system for the roots of
> zero restriction.

On the dual of the relations the action is by inverse pullback.
The resulting infinitesimal action is the negative transpose. The
[duality on weights](QINilpotent/PaperII/SymbolCohomologyInverse/Relations.lean)
and the [comparison of chambers](QINilpotent/PaperII/SymbolCohomologyAudit/Theorem.lean)
therefore keep the direction of the loss order. The
[restriction and cup tests](QINilpotent/PaperII/SymbolCohomologyTotal/Theorem.lean)
use the whole cohomology of the ideal, decomposed by degree.

<a id="ii-raise-character"></a>

## Paper II §20, maximise a single weight in the character kernel

It suffices first to translate a characteristic pair until the highest
horizontal covector component is non-zero. This uses irreducibility on
the horizontal space alone. A generic dominant torus limit in the
projective product then gives a pair \(([\alpha],[w])\) with \(w\)
of pure weight. Among pairs over \([\alpha]\) with \(w\) a weight
vector choose one for which this weight has maximal height. The linear
kernel at \(\alpha\) is stable under raisings since they kill \(\alpha\).
Thus all raisings kill \(w\). This removes the simultaneous density
argument over all irreducible summands.

See [the maximum](QINilpotent/PaperII/SymbolComplexTop/Maximal.lean)
and [the highest character](QINilpotent/PaperII/SymbolComplexTop/Theorem.lean).

<a id="ii-restrict-cycle"></a>

## Paper II §20, restrict the twisted equation directly to cycles

Use the boundary \(\partial\) dual to \(d_0\). For any cycle \(z\)
in \(\mathfrak k=\ker\alpha\) of Carnot weight \(q\), take a horizontal
\(X\) with \(\alpha(X)=1\) and evaluate
\((d_0+\alpha\wedge)\gamma=0\) on \(X\wedge z\). This gives
\[
  \gamma(z)=-\gamma\big(\partial(X\wedge z)\big).
\]
The new chain is again a cycle in the ideal, of the same exterior
degree and Carnot weight one larger. Here one uses \(\partial z=0\)
and the ideal property. Iteration terminates since the exterior degree
is fixed. The weight-\(q\) component of \(\gamma\) is \(w\), so
\(w(z)=0\). This proves the required vanishing on restriction and
dispenses with acyclicity of the entire twisted complex.

See [the absolute-weight argument](QINilpotent/PaperII/SymbolComplexEliminate/Restriction.lean)
and [the restricted-weight version](QINilpotent/PaperII/SymbolTestElimination/Restriction.lean).

<a id="ii-cap-lift"></a>

## Paper II §21, lift cycles by contraction with the highest covector

The proof of short:relation can pass directly to the required highest
covector on the ideal. Keep \(x,\alpha,\lambda\) as in the draft and
write \(\iota=\iota_\alpha\) for contraction on chains. Represent the
non-zero highest class by its functional \(c\) on two-cycles. Since
its restriction to \(\mathfrak k\) vanishes, \(c(B)=\beta(\iota B)\)
on cycles. Indeed the kernel of contraction there consists of cycles
in the ideal. Extend the functional on the image by weight spaces,
taking \(\beta\) of degree \(q-1\) and weight \(\lambda-\mu\).
It kills \([\mathfrak k,\mathfrak k]\) by evaluation on
\(\partial(x\wedge y\wedge z)\) for \(y,z\in\mathfrak k\).

Give a vector of weight \(-\theta\) and degree \(j\) loss
\(j\mu-\theta\). We claim that every weight vector \(u\in\mathfrak k\)
of degree \(j\ge q-1\) and loss at most \(q\mu-\lambda\) equals
\(\iota B\) for a two-cycle \(B\) of the same loss. Descend on \(j\),
starting above the last layer. The vector \(\partial(x\wedge u)\)
has degree \(j+1\), lies in the ideal and has the same loss. Write
it as \(\iota B'\) by induction. Now \(B'\) is a cycle of degree
\(j+2>q\), so the loss hypothesis makes it a boundary \(\partial C\),
with \(C\) of the same weight. Taking
\[
 B=x\wedge u+\iota C
\]
works since \(\partial\iota+\iota\partial=0\) and \(\iota^2=0\).

For a positive root operator \(E\) of root \(\xi\), a non-zero
\(\beta(Eu)\) would require \(j=q-1\) and loss
\(q\mu-\lambda-\xi\). The claim supplies \(B\). As \(E\) kills
\(\alpha\), we have \(\beta(Eu)=c(EB)=0\) by highest weight.
Thus \(\beta\) is already a highest vector on the ideal. Continue
with \(N^{q-2}\beta\) as in the draft, retaining the injectivity of
\(N\) in degrees at least two and its commutation with the raisings.
This avoids proving the full quotient identification in short:ideal.

See [factorisation](QINilpotent/PaperII/SymbolComplexCap/Divides.lean),
[the lift](QINilpotent/PaperII/SymbolComplexCap/Lift.lean) and
[the highest-vector check](QINilpotent/PaperII/SymbolComplexCap/Lower.lean).

<a id="ii-extra-rows"></a>

## Paper II §22, testing the split diagrams

The two proofs can share the reduction to five diagrams. Only the first proof uses the volume comparison on these five diagrams. For the proper double bond the [inverse symplectic bivector](QINilpotent/PaperII/FourStrings/Exclude.lean) on the four weight lines has loss of height three. It excludes the two three-node diagrams by restriction to the face. The adjoint cases can be tested using the highest root and reflections.

For the short module of \(G_2\) take the seven successive weight vectors and use the symmetric form \(b\) with antidiagonal \(1,-1,1,-2,1,-1,1\). On a line plus this module let
\[
 T_v(t,w)=(6b(v,w),\,tv+v\times w).
\]
Here are explicit entries for [the alternating product](QINilpotent/PaperII/SevenModule/Cross.lean).
Number the basis \(e_0,\ldots,e_6\) in order down the string, with
\(x=e_0\) and \(z=e_3\).
For \(e^{ijk}=e^i\wedge e^j\wedge e^k\) put
\[
 b(u\times v,w)=2(-e^{036}+e^{045}+e^{126}-e^{135}+e^{234})(u,v,w).
\]
The six successive [lowering steps](QINilpotent/PaperII/SevenModule/Letters.lean)
are short, long, short, short, long, short, with coefficients
\(1,1,1,2,1,1\). On the same edges in the same order the reverse
coefficients are \(1,1,2,1,1,1\). These four infinitesimal operators
[preserve](QINilpotent/PaperII/SevenModule/Action.lean) \(b\) and the
three-form. A skew endomorphism commuting with this action is scalar
on each of the two inequivalent absolutely irreducible summands, hence
zero. The operators \(T_v\) are skew for \(-st+6b(v,w)\). The [first bracket](QINilpotent/PaperII/SevenMatrix/Columns.lean) vanishes. For the central weight vector \(z\) and the top vector \(x\), the [exact identity](QINilpotent/PaperII/SevenMatrix/Cycle.lean) is \((\operatorname{ad}T_z)^3 T_x=-64T_x\). This gives a small non-nilpotent target with a direct calculation on the seven basis vectors.

<a id="ii-triangular-exterior"></a>

## Paper II §23, use a triangular operator in the exterior calculation

Keep \(\partial=A+B\) and put \(d=\partial^*\). Consider
\[
  dA+Ad=\{A,A^*\}+\{A,B^*\}.
\]
In the mixed bracket \([E_j,F_i]\) the negative-root component cancels
against the second anticommutator, by the trace identity in the draft.
Each remaining positive-root term \(\varepsilon_j\iota_i\) strictly
increases the sum of the root heights of the exterior factors since
\(\alpha_j-\alpha_i>0\).

On a non-zero \(C\)-invariant \(d\)-cocycle of positive exterior degree
and positive total \(H\)-value take the non-zero component of least such
sum. In this component only the diagonal block contributes. Pair with
the component itself. As in the draft the torus contributes the strictly
positive scalar \((\lambda+\sigma,\sigma)\), the compact part contributes
a negative sum of squares of skew actions, and \(\sum_i F_i E_i\) is
non-negative. The two latter contributions are therefore non-negative.

Thus \(dA\) is injective on the finite-dimensional space of these
cocycles at fixed degree and weight. It preserves that space, so is onto.
All such cocycles are exact. In degree zero the kernel consists precisely
of vectors killed by the raisings. This suffices for the Euler calculation
and avoids the term \(\{B,B^*\}\).

See [the expansion](QINilpotent/PaperII/ShortExterior/Expansion.lean),
[the root entries](QINilpotent/PaperII/ShortRoot/Entries.lean),
[the triangular argument](QINilpotent/PaperII/ShortExterior/Triangle.lean),
[positivity](QINilpotent/PaperII/ShortExterior/Positive.lean)
and [exactness](QINilpotent/PaperII/ShortExterior/Exact.lean).

<a id="ii-quadratic-response"></a>

## Paper II §23, keep a fixed basis in the quadratic calculation

Use the scalar product \((X,Y)_\alpha\) on simple lowerings for which
\([X^{\mathsf T},Y]=(X,Y)_\alpha H+K_{XY}\), with \(K_{XY}\) skew.
It is a positive multiple of the Frobenius scalar product.
Since \(K_{XY}x=0\),
\[
 X^{\mathsf T}Y^2x=(S_YX)x,\qquad
 S_YX=[K_{XY},Y]+2(q-1)(X,Y)_\alpha Y .
\]
Taking Frobenius products gives
\[
 \langle X,S_YX\rangle_{\rm F}
  =\|K_{XY}\|_{\rm F}^2+
   2(q-1)(X,Y)_\alpha\langle X,Y\rangle_{\rm F}.
\]
Sum over any fixed orthonormal basis of lowerings \(Y\). The sum is
strictly positive for \(X\ne0\) in the required range \(q>2\).
Thus the summed response is invertible. This calculation also applies
when the double root occurs.

See [the response](QINilpotent/PaperII/ShortQuadratic/Response.lean)
and [the trace identity](QINilpotent/PaperII/ShortQuadratic/Positive.lean).

<a id="ii-odd-string"></a>

## Paper II §23, dispose of the odd string by Jacobi

In the reduced case with \(q\ge3\) odd, the simple lowering space is
one-dimensional. Put \(v_i=F^ix\), \(0\le i\le q\).
The bracket \([v_0,v_{q-1}]\) has \(H\)-value two, and \(C\) fixes it
since \(q-1\) is even. It vanishes by short:euler. Raising repeatedly
gives \([v_0,v_i]=0\) for \(i<q\), and reflection gives
\([v_q,v_i]=0\) for \(i>0\). Lowering the first equality gives
\[
 [v_0,v_q]=-[v_1,v_{q-1}].
\]
Consequently \(v_0\) commutes also with \([v_0,v_q]\) by Jacobi.
For all other pairs of string vectors Jacobi and the two outside
rows give \([v_0,[v_i,v_j]]=0\) directly. Hence
\([v_0,V_2]=0\), contrary to the hypothesis on the first kernel.
This dispenses with the decomposition of \(\Lambda^2 L_q\) and the
argument with a symplectic orthogonal.

See [the outside rows](QINilpotent/PaperII/ShortOdd/Ends.lean)
and [the Jacobi calculation](QINilpotent/PaperII/ShortOdd/Theorem.lean).

<a id="ii-double-mark"></a>

## Paper II §24, reach the even cases directly from the two strings

In the non-reduced case the long string gives \(q/2\) a positive
integer. If \(q=2\), the reflected bottom space is a line and both
\(X^2x\) and \(Zx\) span it, for a unit simple lowering \(X\) in the
string convention and a non-zero long lowering \(Z\). Rescale \(Z\)
so that \(Zx=X^2x\). Raising this equality gives
\([X^{\mathsf T},Z]x=2Xx\). Both operators are simple lowerings, and
evaluation at \(x\) is injective on that space. Thus
\([X^{\mathsf T},Z]=2X\), in contradiction with
\[
 \langle [X^{\mathsf T},Z],X\rangle_{\rm F}
   =\langle Z,[X,X]\rangle_{\rm F}=0 .
\]

This gives exactly the alternative needed for the next two notes,
\(q=4\) or \(q\ge6\) even. The stronger divisibility by four in
the manuscript is not needed for those targets. Retain the original
argument if using its highest-root models.

See [the mark](QINilpotent/PaperII/DoubleWall/Mark.lean),
[the pairing](QINilpotent/PaperII/Wall/Pairing.lean) and
[the case split](QINilpotent/PaperII/ShortCoupling/Large.lean).

<a id="ii-one-proof-for-mark-four"></a>

## Paper II §§23–24, a common argument for mark four

The following replacement works for reduced and non-reduced systems. It avoids the analysis of the absolute diagram at this point. Let \(\mathfrak d\) be the real derived algebra, stable under adjoint, \(H\) the simple coroot, \(x\) a unit highest vector and \(q=\mu(H)\). For even \(q\), comparison of lowering words with their contragredients gives a [symmetric involution](QINilpotent/PaperII/Spherical/Reversal.lean) \(J\), with \(JX=-X^*J\) on \(\mathfrak d\). Define \(B(v,w)=\langle Jw,v\rangle\) and
\[
 \operatorname{tr}(m(v,w)X)=\langle w,Xv\rangle,\qquad
 r(v,w)=m(v,Jw)\quad (X\in\mathfrak d).
\]
The trace pairing on \(\mathfrak d\) is non-degenerate by adjoint stability. The [moment](QINilpotent/PaperII/ShortMoment/Basic.lean) \(r\) is alternating and equivariant.

For a Frobenius orthonormal basis \(E_i\) of \(\mathfrak d\) put
\(K(X)=\sum E_i^* X E_i\). The two bases \(E_i^*,E_i\) are dual for
the trace pairing. Invariance makes \(\sum E_i^*E_i\) commute with
\(\mathfrak d\), so it is \(cI\) by the highest line and generation.
Since adjunction permutes orthonormal bases,
\[
  2cX-2K(X)=\sum_i[E_i^*,[E_i,X]]\in\mathfrak d
  \qquad(X\in\mathfrak d).
\]
See [the scalar contraction](QINilpotent/PaperII/ShortCasimir/Scalar.lean)
and [the double commutator](QINilpotent/PaperII/ShortCasimir/Double.lean).
Thus \(K(H)\) belongs to the symmetric neutral part of \(\mathfrak d\),
hence is a multiple of \(H\).

At \(q=4\) put \(k=4/\operatorname{tr}(H^2)\) and \(Pv=m(v,x)x\).
The [top moment](QINilpotent/PaperII/ShortAxis/Top.lean) is \(m(x,x)=kH\).
For a simple lowering \(F\), \(F^*x=0\), so
\(m(Fx,x)=[F,kH]=2kF\). Hence \(P=kH\) on the two positive levels.
On negative levels \(m(v,x)=0\), since its weight would be below
\(-4\). The [calculation on lowering words](QINilpotent/PaperII/ShortAxis/Words.lean)
and the fact that \(J\) exchanges opposite levels give
\[
 PH+JPHJ=\frac{4H^2}{\operatorname{tr}(H^2)}.
\]
Thus \(\langle x,K(H)x\rangle=\operatorname{tr}(PH)=2\). Equivariance and generation by the simple strings give \(K(X)=X/2\) throughout \(\mathfrak d\). See [the compression](QINilpotent/PaperII/ShortAxis/Pair.lean), [the axis](QINilpotent/PaperII/ShortAxis/Trace.lean) and [the extension](QINilpotent/PaperII/ShortAxis/Half.lean).

Expanding the squared norm of the cyclic sum of \(r(u,v)w\) on an orthonormal basis now gives zero. The two cross terms use \(K(X)=X/2\). This is [Jacobi](QINilpotent/PaperII/ShortJacobi/Theorem.lean) for the bracket on \(\mathfrak d\oplus V\) with \([u,v]=r(u,v)\). The target has no invariant vector, and the simple quadratic relations vanish by weights. A non-zero nilpotent image would contain a non-zero element commuting with every element of \(V\). The [centraliser calculation](QINilpotent/PaperII/ShortCoupling/Algebra.lean) rules this out. This proves [the exclusion at four](QINilpotent/PaperII/ShortCoupling/Theorem.lean).

The [non-reduced route](QINilpotent/PaperII/ShortCoupling/Large.lean)
uses this argument. In the reduced case it is also available. The
[actual reduced case split](QINilpotent/PaperII/ShortCubic/Theorem.lean)
uses the [trace-free symmetric matrix target](QINilpotent/PaperII/ShortVector/Four.lean)
at \(q=4\). Using the common argument in the text would avoid a second
construction for this value.

<a id="ii-one-target-for-larger-even-marks"></a>

## Paper II §§23–24, one target for all larger even marks

Keep the preceding notation and let \(q\geq6\) be even. Put \(t=q/\operatorname{tr}(H^2)\), \(a=t(q-4)>0\). On \(\mathbb R\oplus\mathfrak d\oplus V\) use the form
\[
 -s^2+a\bigl(\operatorname{tr}(X^2)+B(w,w)\bigr).
\]
The operators
\[
 T_v(s,X,w)=\bigl(aB(v,w),-r(v,w),sv+Xv\bigr)
\]
are [skew](QINilpotent/PaperII/LargeMatrix/Skew.lean) and transform equivariantly. For a first descendant \(y=Fx\) the only substantial quadratic calculation is on the \(V\)-block. Starting at \(Jx\) and raising, one finds
\[
 r(x,w)x=tq B(x,w)x,\qquad
 r(x,w)y=t(q-2)B(x,w)y+2tB(y,w)x.
\]
Differentiating the first identity by \(F\) gives
\[
 r(y,w)x+r(x,w)y=tq\bigl(B(x,w)y+B(y,w)x\bigr).
\]
Subtraction gives precisely \([T_x,T_y]w=0\). On the other blocks the same commutator vanishes by weights, since \(2q-2>8\) and the adjoint weights lie between \(-4\) and \(4\). See [the moment identities](QINilpotent/PaperII/LargeWeight/First.lean) and [the simple brackets](QINilpotent/PaperII/LargeMatrix/Simple.lean).

A skew endomorphism commuting with \(\mathfrak d\) kills \(V\) by the highest line calculation and kills the first line by skewness and absence of fixed vectors in the other summands. Its restriction to the adjoint summand is symmetric for the trace pairing on brackets, hence also vanishes. See [the trace argument](QINilpotent/PaperII/LargeFixed/Trace.lean). Descent would therefore make the generated algebra nilpotent.

For a direct contradiction take \(D=[T_x,T_{Jx}]\), \(e=(1,0,0)\), and \(\rho=a+tq\). Then \(De=-2tH,\ DH=-2qa e,\ Dx=\rho x\). If \(Ue=b x,\ UH=c x\), the two coefficients for \([D,U]\) are
\[
 (\rho b+2tc,\ \rho c+2qab).
\]
Starting with \(T_x\) gives \((1,q)\), so both coefficients remain strictly positive. This [recurrence](QINilpotent/PaperII/LargeCycle/Positive.lean) contradicts nilpotence. The construction uses the original real module in every rank-one case with these marks.
