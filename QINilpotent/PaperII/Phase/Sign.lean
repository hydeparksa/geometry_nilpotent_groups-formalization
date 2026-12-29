module

public import QINilpotent.PaperII.Primitive.Conclusion

/-! Fix the sign on the source plane. Positive and negative
coordinates obey the two conjugate first-order systems. Negative
coordinates are closed under taking the primitive of a product. -/
@[expose] public section
namespace QINilpotent.PaperII.Phase
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial
open QINilpotent.PaperII.Fibres Graph PlaneCR Complex
open scoped RealInnerProductSpace InnerProduct
open Plane
open scoped ComplexConjugate

variable {p q f g h : ℂ → ℂ} {s : Set ℂ} {x y : ℂ} {ι : Type*}

noncomputable def rot (s : Set ℂ) (z : ℂ) : ℂ := by
  classical
  exact if z ∈ s then I else -I

noncomputable def defect (s : Set ℂ) (f : ℂ → ℂ) (x : ℂ) : ℂ :=
  fderiv ℝ f x I - rot s x * fderiv ℝ f x 1

def Positive (s : Set ℂ) (f : ℂ → ℂ) : Prop :=
  LocallyLipschitz f ∧ ∀ᵐ x, defect s f x = 0

def Negative (s : Set ℂ) (p : ℂ → ℂ) : Prop :=
  LocallyLipschitz p ∧ ∀ᵐ x, fderiv ℝ p x I = -(rot s x) * fderiv ℝ p x 1

theorem conj_rot (s : Set ℂ) (x : ℂ) : conj (rot s x) = -rot s x := by
  unfold rot
  split <;> simp

theorem conjugate (d : DifferentiableAt ℝ f x) (y : ℂ) :
    fderiv ℝ (fun z => conj (f z)) x y = conj (fderiv ℝ f x y) := by
  let L := conjCLE.toContinuousLinearMap
  have t := (L.hasFDerivAt.comp x d.hasFDerivAt).fderiv
  exact DFunLike.congr_fun t y

theorem Negative.conjugate_pos (a : Negative s p) :
    Positive s (fun z => conj (p z)) := by
  refine ⟨conjCLE.toContinuousLinearMap.lipschitzWith.locallyLipschitz.comp a.1,?_⟩
  filter_upwards [Primitive.ae_diff a.1,a.2] with z d t
  rw [defect,conjugate d,conjugate d,t,map_mul,map_neg,conj_rot,neg_neg,sub_self]

theorem Positive.conjugate_neg (a : Positive s p) :
    Negative s (fun z => conj (p z)) := by
  refine ⟨conjCLE.toContinuousLinearMap.lipschitzWith.locallyLipschitz.comp a.1,?_⟩
  filter_upwards [Primitive.ae_diff a.1,a.2] with z d t
  rw [conjugate d,conjugate d,sub_eq_zero.mp t,map_mul,conj_rot]

theorem negative_one (s : Set ℂ) : Negative s (fun _ => 1) := by
  refine ⟨(LipschitzWith.const _).locallyLipschitz,?_⟩
  filter_upwards with z
  simp

theorem Negative.integrate (a : Negative s p) (b : Negative s q) :
    ∃ h : ℂ → ℂ, Negative s h ∧ ∀ᵐ x, defect s h x = p x * defect s q x := by
  have c : Primitive.Parallel p q := by
    filter_upwards [a.2,b.2] with x u v
    rw [u,v]
    ring
  obtain ⟨h,l,t⟩ := Primitive.primitive a.1 b.1 c
  refine ⟨h,⟨l,?_⟩,?_⟩
  · filter_upwards [t,b.2] with x u v
    simp only [u,Primitive.form,smul_apply,smul_eq_mul,v]
    ring
  filter_upwards [t] with x u
  simp only [defect,u,Primitive.form,smul_apply,smul_eq_mul]
  ring

end QINilpotent.PaperII.Phase
