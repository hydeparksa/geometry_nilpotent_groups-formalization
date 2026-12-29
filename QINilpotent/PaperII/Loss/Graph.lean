module

public import QINilpotent.PaperII.Loss.Triangular
public import QINilpotent.Common.Polynomial.Regularity

/-! Represent a graph map by an operator on V vanishing
on the orthogonal complement of the face. -/
@[expose] public section
namespace QINilpotent.PaperII.Loss
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}
    {P Q : Submodule ℝ (V →L[ℝ] V)}
    {W : Type*} [AddCommGroup W] [Module ℝ W] {j l z : W} {π : (T →ₗ[ℝ] ℝ) →ₗ[ℝ] W}
variable {d : System G T W}

noncomputable def System.graph (d : System G T W) (v : d.Parameters) :=
  exp (d.total v) * (d.row 0).starProjection

noncomputable def System.remainder (d : System G T W) (a : d.indices) (v : d.Parameters) :=
  (d.row a.val).starProjection * (exp (d.below (d.height a.val) v) * (d.row 0).starProjection)

noncomputable def System.restrict (d : System G T W) (a : d.indices) :
    d.part a.val →ₗ[ℝ] (V →L[ℝ] V) :=
  (LinearMap.mulRight ℝ (d.row 0).starProjection).comp (d.part a.val).subtype

theorem System.injective (d : System G T W) (a : d.indices) : Function.Injective (d.restrict a) := by
  intro X Y e
  apply Subtype.ext
  apply d.restrict_injective X.property Y.property
  intro x m
  have t := DFunLike.congr_fun e x
  change X.val ((d.row 0).starProjection x) = Y.val ((d.row 0).starProjection x) at t
  rwa [Submodule.starProjection_eq_self_iff.mpr m] at t

theorem System.triangular (d : System G T W) (a : d.indices) (v : d.Parameters) :
    (d.row a.val).starProjection * d.graph v = d.restrict a (v a) + d.remainder a v :=
  ContinuousLinearMap.ext fun x => d.short_tri v a ((d.row 0).starProjection_apply_mem x)

theorem System.exp_polynomial (d : System G T W) (s : Finset d.indices) :
    PolynomialMap (fun v => exp (d.portion s v)) := by
  obtain ⟨n,_,e⟩ := d.series
  have q : (fun v => exp (d.portion s v)) =
      fun v => ∑ k ∈ Finset.range n, (k.factorial : ℝ)⁻¹ • (d.portion s v)^k :=
    funext fun v => e _ (d.portion_mem s v)
  rw [q]
  exact .sum _ fun k _ => .smul (.const _) ((PolynomialMap.linear (d.portion s)).pow k)

theorem System.graph_polynomial (d : System G T W) : PolynomialMap d.graph :=
  (d.exp_polynomial Finset.univ).map (LinearMap.mulRight ℝ (d.row 0).starProjection)

theorem System.remainder_polynomial (d : System G T W) (a : d.indices) :
    PolynomialMap (d.remainder a) :=
  ((d.exp_polynomial (Finset.univ.filter (fun b => d.height b.val < d.height a.val))).map
    (LinearMap.mulRight ℝ (d.row 0).starProjection)).map
    (LinearMap.mulLeft ℝ (d.row a.val).starProjection)

theorem System.remainder_agree (d : System G T W) (a : d.indices) {v w : d.Parameters}
    (h : ∀ b : d.indices, d.height b.val < d.height a.val → v b = w b) :
    d.remainder a v = d.remainder a w := by rw [remainder,remainder,d.below_eq h]

end QINilpotent.PaperII.Loss
