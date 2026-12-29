module

public import QINilpotent.PaperII.Plane.Oriented

/-! A real injective derivative into a complex line is
oriented by the ordered basis consisting of its first vector
and that vector's rotation. Equivalently, the inverse image of
the rotation lies in the upper half-plane. -/
@[expose] public section
namespace QINilpotent.PaperII.Plane
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial
open QINilpotent.PaperII.Fibres Graph PlaneCR Complex
open scoped RealInnerProductSpace InnerProduct
open Hankel

variable {h a : ℂ → ℂ} {s : Set ℂ} {x y z : ℂ} {A : ℂ →L[ℝ] ℂ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ → E}
variable [FiniteDimensional ℝ E] {J : E →L[ℝ] E} {ξ η : E →L[ℝ] ℝ}

def Positive (J : E →L[ℝ] E) (A : ℂ →L[ℝ] E) : Prop :=
  ∃ z, 0 < z.im ∧ A z = J (A 1)

def direct (J : E →L[ℝ] E) (f : ℂ → E) := {x | Positive J (fderiv ℝ f x)}

omit [FiniteDimensional ℝ E] in
theorem line (j : ∀ v, J (J v) = -v) {A : ℂ →L[ℝ] E}
    (i : Function.Injective A) (b : J (A 1) ∈ range A) :
    ∃ p q : ℝ, q ≠ 0 ∧ A I = p • A 1 + q • J (A 1) ∧ (Positive J A ↔ 0 < q) := by
  obtain ⟨z,h⟩ := b
  have n : A 1 ≠ 0 := (map_ne_zero_iff A i).mpr one_ne_zero
  have t := (eval A z).symm.trans h
  have m : z.im ≠ 0 := by
    intro w
    rw [w,zero_smul,add_zero] at t
    have e : (z.re ^ 2 + 1) • A 1 = 0 := by
      have u := congrArg J t
      rw [j,map_smul,← t,smul_smul] at u
      rw [add_smul,one_smul,pow_two,u,neg_add_cancel]
    exact (by nlinarith [sq_nonneg z.re] : z.re ^ 2 + 1 ≠ 0)
      ((smul_eq_zero.mp e).resolve_right n)
  refine ⟨-(z.im⁻¹ * z.re),z.im⁻¹,inv_ne_zero m,?_,?_⟩
  · rw [← t,smul_add,smul_smul,inv_smul_smul₀ m,neg_smul,neg_add_cancel_left]
  rw [inv_pos]
  exact ⟨fun ⟨w,p,g⟩ => (i (g.trans h.symm)) ▸ p,fun k => ⟨z,k,h⟩⟩

omit [FiniteDimensional ℝ E] in
theorem oriented (j : ∀ v, J (J v) = -v)
    (r : ∀ᵐ x, Function.Injective (fderiv ℝ f x) ∧
      J (fderiv ℝ f x 1) ∈ range (fderiv ℝ f x)) : Oriented J f (direct J f) := by
  filter_upwards [r] with x k
  have n := (map_ne_zero_iff _ k.1).mpr one_ne_zero
  have d : DifferentiableAt ℝ f x := by
    by_contra v
    exact n (by rw [fderiv_zero_of_not_differentiableAt v]; rfl)
  exact ⟨d,n,line j k.1 k.2⟩

end QINilpotent.PaperII.Plane
