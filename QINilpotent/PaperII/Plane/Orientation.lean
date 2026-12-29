module

public import QINilpotent.PaperII.Plane.Matrix

/-! Project the two-dimensional source to the abelian
target. The two derivatives of every auxiliary coordinate have
the same relation as those of the projection. -/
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
variable {ι : Type*} [Countable ι] {b : ι → ℂ → ℂ}

def Related (A B : ℂ →L[ℝ] ℂ) : Prop :=
  ∃ p q : ℝ, A 1 ≠ 0 ∧ A I = p • A 1 + q • (I * A 1) ∧ B I = p • B 1 + q • (I * B 1)

theorem cofactor (l : LocallyLipschitz h)
    (t : ∀ᵐ x, DifferentiableAt ℝ h x ∧ DifferentiableAt ℝ a x ∧
      Related (fderiv ℝ h x) (fderiv ℝ a x)) :
    ∀ᵐ x ∂vol, Admissible.diff chart LinearMap.id (fun z : C => a z.toAdd) x
      (stratified.cofactorField (lift h) I x) =
        I • Admissible.diff chart LinearMap.id (fun z : C => a z.toAdd) x
          (stratified.cofactorField (lift h) 1 x) := by
  have b : ∀ᵐ x ∂vol, DifferentiableAt ℝ a x.toAdd ∧
      Related (fderiv ℝ h x.toAdd) (fderiv ℝ a x.toAdd) := t.mono fun _ k => k.2
  filter_upwards [at_tangent l (t.mono fun _ k => k.1),b] with x u v
  obtain ⟨d,p,q,n,w,k⟩ := v
  have z (y) : stratified.cofactorField (lift h) y x = adjugate (fderiv ℝ h x.toAdd) y := by
    exact (stratified.cofactor_incl (lip l) x y).trans (by rw [u]; rfl)
  have f : Admissible.diff chart LinearMap.id (fun z : C => a z.toAdd) x =
      (fderiv ℝ a x.toAdd).toLinearMap := derivative d
  rw [z,z,f]
  exact compare n w k

theorem admissible (l : LocallyLipschitz h) (m : MeasurableSet s)
    (r : ∀ᵐ x, DifferentiableAt ℝ h x ∧ (fderiv ℝ h x).det ≠ 0 ∧
      (x ∈ s ↔ 0 < (fderiv ℝ h x).det))
    (p : Separating b) (d : ∀ j, LocallyLipschitz (b j))
    (t : ∀ j, ∀ᵐ x, DifferentiableAt ℝ (b j) x ∧
      Related (fderiv ℝ h x) (fderiv ℝ (b j) x)) :
    Law stratified vol (lift h) (show Set C from s) := by
  have q : ∀ᵐ x ∂vol, (fderiv ℝ h x.toAdd).det ≠ 0 ∧
      (x.toAdd ∈ s ↔ 0 < (fderiv ℝ h x.toAdd).det) := r.mono fun _ k => k.2
  have z : ∀ᵐ x ∂vol, signed chart dilations (lift h) x ≠ 0 ∧
      (x.toAdd ∈ s ↔ 0 < signed chart dilations (lift h) x) := by
    filter_upwards [at_tangent l (r.mono fun _ e => e.1),q] with x e f
    rwa [signed,e]
  exact Hankel.orientation (a := fun j (x : C) => b j x.toAdd) stratified (lip l)
    (z.mono fun _ k => k.1) m (z.mono fun _ k => k.2) flat Function.surjective_id p d
    (fun j => cofactor l ((r.and (t j)).mono fun _ e => ⟨e.1.1,e.2⟩))

end QINilpotent.PaperII.Plane
