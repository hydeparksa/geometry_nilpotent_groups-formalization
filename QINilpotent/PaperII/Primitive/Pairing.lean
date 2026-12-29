module

public import QINilpotent.PaperII.Primitive.Regular

/-! A compactly supported Lipschitz factor makes the
integral of a Jacobian vanish. This is the cofactor identity
on the whole abelian plane. -/
@[expose] public section
namespace QINilpotent.PaperII.Primitive
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial
open QINilpotent.PaperII.Fibres Graph PlaneCR Complex
open scoped RealInnerProductSpace InnerProduct
open Plane

variable {p q f g h : ℂ → ℂ} {a b χ : ℂ → ℝ} {x y z u v : ℂ} {s : Set ℂ}
    {A : ℂ → ℂ →L[ℝ] ℂ} {φ : ContDiffBump (0 : ℂ)} {r t : ℝ} {k l : ℝ≥0}

def Zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℂ → E) : Prop :=
  Integrable f ∧ (∫ x, f x) = 0

theorem Zero.sub (h : Zero a) (k : Zero b) : Zero (fun x => a x - b x) :=
  ⟨h.1.sub k.1,by rw [integral_sub h.1 k.1,h.2,k.2,sub_zero]⟩

theorem Zero.add (h : Zero a) (k : Zero b) : Zero (fun x => a x + b x) :=
  ⟨h.1.add k.1,by rw [integral_add h.1 k.1,h.2,k.2,add_zero]⟩

theorem Zero.combine (h : Zero a) (k : Zero b)
    (t : ∀ᵐ x, (p x).re = a x ∧ (p x).im = b x) : Zero p := by
  have n : (fun x => (↑(a x) : ℂ) + ↑(b x) * I) =ᵐ[volume] p := by
    filter_upwards [t] with x u
    rw [← u.1,← u.2,re_add_im]
  have i : Integrable (fun x => (↑(a x) : ℂ)) := ofRealCLM.integrable_comp h.1
  have j : Integrable (fun x => (↑(b x) : ℂ)) := ofRealCLM.integrable_comp k.1
  refine ⟨(i.add (j.mul_const I)).congr n,?_⟩
  rw [integral_congr_ae n.symm,integral_add i (j.mul_const I),integral_mul_const,
    integral_complex_ofReal,integral_complex_ofReal,h.2,k.2,ofReal_zero,zero_mul,add_zero]

theorem real_pair (l : LocallyLipschitz a) (k : LocallyLipschitz b)
    (c : HasCompactSupport a) :
    Zero (fun x => fderiv ℝ a x I * fderiv ℝ b x 1 - fderiv ℝ a x 1 * fderiv ℝ b x I) := by
  let g (x : C) := a x.toAdd
  let h := ofRealCLM ∘ b
  have v := ofRealCLM.lipschitzWith.locallyLipschitz.comp k
  have r := stratified.cofactor_field vol (lip v) I
  let f (x : C) := Admissible.diff chart LinearMap.id g x (stratified.cofactorField (lift h) I x)
  have i : Integrable f vol := (Admissible.pairing stratified r (f := g) l c le_rfl).1
  have z : (∫ x, f x ∂vol) = 0 := by
    simpa only [setIntegral_univ] using (Law.all stratified vol (lip v)).test I (f := g) l c
  have d : ∀ᵐ x ∂vol, DifferentiableAt ℝ a x.toAdd ∧ DifferentiableAt ℝ b x.toAdd :=
    (Leaf.ae_diff (μ := volume) l).and (Leaf.ae_diff k)
  have w : f =ᵐ[vol] fun x => fderiv ℝ a x.toAdd I * fderiv ℝ b x.toAdd 1 -
      fderiv ℝ a x.toAdd 1 * fderiv ℝ b x.toAdd I := by
    filter_upwards [at_tangent v (ae_diff v),d] with x m b'
    have h' : stratified.cofactorField (lift h) I x = adjugate (fderiv ℝ h x.toAdd) I :=
      (stratified.cofactor_incl (lip v) x I).trans (by rw [m]; rfl)
    have u : Admissible.diff chart LinearMap.id g x = (fderiv ℝ a x.toAdd).toLinearMap :=
      derivative b'.1
    unfold f
    rw [h',u,column]
    unfold h
    rw [fderiv_comp _ ofRealCLM.differentiableAt b'.2]
    simp only [ContinuousLinearMap.fderiv,ContinuousLinearMap.comp_apply,ofRealCLM_apply,
      ofReal_re,ContinuousLinearMap.coe_coe,map_add,map_smul,smul_eq_mul]
    ring
  exact ⟨i.congr w,(integral_congr_ae w.symm).trans z⟩

theorem pair (l : LocallyLipschitz p) (k : LocallyLipschitz q) (c : HasCompactSupport p) :
    Zero (fun x => fderiv ℝ p x I * fderiv ℝ q x 1 -
      fderiv ℝ p x 1 * fderiv ℝ q x I) := by
  have t (P Q : ℂ →L[ℝ] ℝ) :=
    real_pair (P.lipschitzWith.locallyLipschitz.comp l)
      (Q.lipschitzWith.locallyLipschitz.comp k) (c.comp_left (map_zero P))
  apply ((t reCLM reCLM).sub (t imCLM imCLM)).combine
    ((t reCLM imCLM).add (t imCLM reCLM))
  filter_upwards [ae_diff l,ae_diff k] with x u v
  simp only [fderiv_comp _ reCLM.differentiableAt u,fderiv_comp _ reCLM.differentiableAt v,
    fderiv_comp _ imCLM.differentiableAt u,fderiv_comp _ imCLM.differentiableAt v,
    ContinuousLinearMap.fderiv,ContinuousLinearMap.comp_apply,sub_re,sub_im,mul_re,mul_im,
    reCLM_apply,imCLM_apply]
  constructor <;> ring

end QINilpotent.PaperII.Primitive
