module

public import QINilpotent.PaperII.Phase.Induction

/-! The first coordinates are supplied by complex linear
functionals and their conjugates. The complex structure need
not preserve the chosen norm. -/
@[expose] public section
namespace QINilpotent.PaperII.Phase
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial
open QINilpotent.PaperII.Fibres Graph PlaneCR Complex
open scoped RealInnerProductSpace InnerProduct
open Plane
open scoped ComplexConjugate

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {J : V →L[ℝ] V} {u : ℂ → V} {s : Set ℂ} {x y : ℂ} {ι : Type*}

noncomputable def sign (s : Set ℂ) (z : ℂ) : ℝ := by
  classical
  exact if z ∈ s then 1 else -1

def Signed (J : V →L[ℝ] V) (u : ℂ → V) (s : Set ℂ) : Prop :=
  ∀ᵐ x, DifferentiableAt ℝ u x ∧ fderiv ℝ u x 1 ≠ 0 ∧
    fderiv ℝ u x I = sign s x • J (fderiv ℝ u x 1)

theorem rot_eq (s : Set ℂ) (x : ℂ) : rot s x = ↑(sign s x) * I := by
  unfold rot sign
  split <;> simp

theorem Signed.oriented (a : Signed J u s) : Oriented J u s := by
  filter_upwards [a] with x h
  refine ⟨h.1,h.2.1,0,sign s x,?_,by rw [zero_smul,zero_add,h.2.2],?_⟩
  · unfold sign
    split <;> norm_num
  by_cases e : x ∈ s <;> simp [sign,e]

theorem Signed.project (a : Signed J u s) (j : ∀ v, J (J v) = -v)
    (l : LocallyLipschitz u) (ξ : V →L[ℝ] ℝ) :
    Positive s (Plane.project J ξ ∘ u) := by
  let L := Plane.project J ξ
  refine ⟨L.lipschitzWith.locallyLipschitz.comp l,?_⟩
  filter_upwards [a] with x h
  rw [defect,fderiv_comp _ L.differentiableAt h.1,ContinuousLinearMap.fderiv,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,h.2.2,map_smul,
    Plane.rotate j,real_smul,rot_eq,mul_assoc,sub_self]

theorem Signed.split (a : Signed J u s) (j : ∀ v, J (J v) = -v)
    (l : LocallyLipschitz u) (ξ : V →L[ℝ] ℝ) :
    Split s (fun x => ↑(ξ (u x))) := by
  let η := (2 : ℝ)⁻¹ • ξ
  have b := a.project j l η
  refine ⟨_,_,b,b.conjugate_neg,?_⟩
  funext x
  simp only [Function.comp_apply,Complex.add_conj,Plane.real,η,smul_apply,smul_eq_mul]
  rw [← mul_assoc,mul_inv_cancel₀ (by norm_num : (2:ℝ) ≠ 0),one_mul]

end QINilpotent.PaperII.Phase
