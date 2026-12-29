module

public import QINilpotent.PaperII.Plane.Orientation

/-! The divergence of the second cofactor column is
the closedness equation for the real coordinate differential.
Keep integrability in the statement to allow subtraction. -/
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
variable {U W : ℂ → ℂ →L[ℝ] ℝ}

noncomputable def turn (ξ : ℂ →L[ℝ] ℝ) : ℂ := (-ξ I) • (1 : ℂ) + ξ 1 • I

def Closed (s : Set ℂ) (U : ℂ → ℂ →L[ℝ] ℝ) : Prop :=
  ∀ χ : ℂ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
    IntegrableOn (fun x => fderiv ℝ χ x (turn (U x))) s ∧
    (∫ x in s, fderiv ℝ χ x (turn (U x))) = 0

theorem Closed.congr (h : Closed s U) (t : U =ᵐ[volume] W) : Closed s W := by
  intro χ c p
  have b : (fun x => fderiv ℝ χ x (turn (U x))) =ᵐ[volume.restrict s]
      (fun x => fderiv ℝ χ x (turn (W x))) := by
    filter_upwards [ae_restrict_of_ae t] with x e
    rw [e]
  exact ⟨(h χ c p).1.congr b,(integral_congr_ae b.symm).trans (h χ c p).2⟩

theorem Closed.sub (h : Closed s U) (k : Closed s W) :
    Closed s (fun x => U x - W x) := by
  have r (x) : turn (U x - W x) = turn (U x) - turn (W x) := by
    simp [turn,sub_smul,add_sub_add_comm,neg_sub]
    module
  intro χ c p
  obtain ⟨a,b⟩ := h χ c p
  obtain ⟨m,n⟩ := k χ c p
  simp only [r,map_sub]
  exact ⟨a.sub m,by rw [integral_sub a m,b,n,sub_zero]⟩

theorem closed (d : ∀ᵐ x, DifferentiableAt ℝ h x ∧ (fderiv ℝ h x).det ≠ 0)
    (u : Law stratified vol (lift h) (show Set C from s)) :
    Closed s (fun x => reCLM.comp (fderiv ℝ h x)) := by
  intro χ c p
  let ψ : Kernel chart := ofChart χ c p (by simp)
  have l : LocallyLipschitz h := u.lip
  have t := at_tangent l (d.mono fun _ k => k.1)
  have w : ∀ᵐ x ∂vol, (fderiv ℝ h x.toAdd).det ≠ 0 := d.mono fun _ k => k.2
  have n : Nonsingular chart dilations vol (lift h) := by
    filter_upwards [w,t] with x b g
    rwa [signed,g]
  let S : Set C := s
  let b (x : C) := gradient chart ψ.val x (stratified.cofactorField (lift h) I x)
  have a : Integrable b (vol.restrict S) := Separation.test_int stratified vol u.lip S ψ I
  have z : (∫ x in S, b x ∂vol) = 0 :=
    (Separation.flux_eq stratified u.lip n u.measurable ψ I).trans (u.free I ψ)
  have g : b =ᵐ[vol.restrict S] fun x => fderiv ℝ χ x.toAdd (turn
      (reCLM.comp (fderiv ℝ h x.toAdd))) := by
    filter_upwards [ae_restrict_of_ae t] with x f
    have v : stratified.cofactorField (lift h) I x = adjugate (fderiv ℝ h x.toAdd) I :=
      (stratified.cofactor_incl u.lip x I).trans (by rw [f]; rfl)
    have r : gradient chart ψ.val x = fderiv ℝ χ x.toAdd :=
      gradient_eq (c.differentiable (by simp) _)
    unfold b
    rw [v,r,column]
    rfl
  exact ⟨a.congr g,(integral_congr_ae g.symm).trans z⟩

end QINilpotent.PaperII.Plane
