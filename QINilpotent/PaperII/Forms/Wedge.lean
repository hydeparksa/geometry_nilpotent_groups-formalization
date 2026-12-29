module

public import QINilpotent.PaperII.Forms.Naturality

/-! Exterior multiplication by a covector and the product rule.
We need only this special case of the exterior product. -/
@[expose] public section
namespace QINilpotent.PaperII.Forms
open Module Filter Topology Weak
open scoped ContDiff

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] {n : ℕ}

noncomputable def wedge (ξ : L →L[ℝ] ℝ) (α : Form L n) : Form L (n+1) :=
  alt (ξ.smulRight α)

theorem wedge_apply (ξ : L →L[ℝ] ℝ) (α : Form L n) (v : Fin (n+1) → L) :
    wedge ξ α v = ∑ j : Fin (n+1), (-1)^j.val • (ξ (v j) * α (j.removeNth v)) := by
  simp only [wedge,alt,ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    ContinuousLinearMap.smulRight_apply,smul_apply,smul_eq_mul]

theorem wedge_pull (ξ : L →L[ℝ] ℝ) (α : Form L n) (A : L →L[ℝ] L) :
    (wedge ξ α).compContinuousLinearMap A =
      wedge (ξ.comp A) (α.compContinuousLinearMap A) := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,wedge_apply,wedge_apply]
  rfl

theorem wedge_smul (t : ℝ) (ξ : L →L[ℝ] ℝ) (α : Form L n) :
    wedge (t • ξ) α = t • wedge ξ α := by
  have eq : (t • ξ).smulRight α = t • ξ.smulRight α := by
    ext x v
    simp [smul_smul,mul_assoc]
  rw [wedge,wedge,eq,alt,ContinuousAlternatingMap.alternatizeUncurryFin_smul]
  rfl

theorem wedge_smul_right (t : ℝ) (ξ : L →L[ℝ] ℝ) (α : Form L n) :
    wedge ξ (t • α) = t • wedge ξ α := by
  have eq : ξ.smulRight (t • α) = t • ξ.smulRight α := by
    ext x
    exact smul_comm _ _ _
  rw [wedge,wedge,eq,alt,ContinuousAlternatingMap.alternatizeUncurryFin_smul]
  rfl

theorem wedge_cont : Continuous (fun p : (L →L[ℝ] ℝ) × Form L n => wedge p.1 p.2) :=
  (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ L ℝ).continuous.comp
    isBoundedBilinearMap_smulRight.continuous

variable {G V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c) [FiniteDimensional ℝ L]

omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] in
theorem ce_smul (t : ℝ) (α : Form L n) : ce e (t • α) = t • ce e α := by
  have eq : chart e (fun _ => t • α) = t • chart e (fun _ => α) := by
    funext z
    rfl
  rw [ce,ce,exterior,exterior,eq,extDeriv_smul]
  rfl

include H in
theorem product {f : G → ℝ} {u : G → Form L n} (hf : smooth e f) (hu : smooth e u) (x : G) :
    exterior e (fun y => f y • u y) x =
      f x • exterior e u x + wedge (gradient e f x) (u x) := by
  have h : smooth e (fun y => f y • u y) := ContDiff.smul hf hu
  rw [split H h,split H hu,ce_smul]
  have grad : gradient e (fun y => f y • u y) x =
      f x • gradient e u x + (gradient e f x).smulRight (u x) := by
    have a := (smoothLaw.translate H.smooth hf x).differentiable (by simp) 0
    have b := (smoothLaw.translate H.smooth hu x).differentiable (by simp) 0
    simpa only [gradient,e.zero,mul_one] using! fderiv_fun_smul a b
  rw [grad,wedge,smul_add,add_right_comm]
  simp only [alt,ContinuousAlternatingMap.alternatizeUncurryFin_add,
    ContinuousAlternatingMap.alternatizeUncurryFin_smul,add_comm]

end QINilpotent.PaperII.Forms
