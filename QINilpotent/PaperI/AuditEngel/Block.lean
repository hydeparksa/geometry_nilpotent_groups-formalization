module

public import QINilpotent.PaperI.ExampleEngel.Theorem
public import QINilpotent.PaperI.AuditHull.Properties
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Global control of the full velocity block in the nonergodic example, in the same frame as the general hull theorem. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Engel
open Module Set
open Filter Topology Scaling Bundle Manifold Metric
open scoped ContDiff Manifold RealInnerProductSpace

open Heis (Plane area)
open Paths
open ContinuousLinearMap (compL)

noncomputable def proj : L →L[ℝ] Plane :=
  (ContinuousLinearMap.snd ℝ Plane Plane).comp (ContinuousLinearMap.fst ℝ (Plane × Plane) Plane)

noncomputable def into : Plane →L[ℝ] L :=
  (ContinuousLinearMap.inl ℝ (Plane × Plane) Plane).comp (ContinuousLinearMap.inr ℝ Plane Plane)

noncomputable def put : (Plane →L[ℝ] Plane) →L[ℝ] (L →L[ℝ] L) :=
  (compL ℝ L Plane L into).comp ((compL ℝ L Plane Plane).flip proj)

noncomputable def fixedBlock : L →L[ℝ] L := ContinuousLinearMap.id ℝ L - into.comp proj

noncomputable def block (r : ℝ) (p : Plane) : L →L[ℝ] L :=
  put (fderiv ℝ (Twist.f r) p) + fixedBlock

theorem block_apply (r : ℝ) (g : G) (v : L) : block r g.v v = frame r g v := by
  change ((0,fderiv ℝ (Twist.f r) g.v v.1.2),0) + (v - ((0,v.1.2),0)) = _
  ext <;> simp [frame]

theorem block_smooth (r : ℝ) : ContDiff ℝ ∞ (block r) :=
  (put.contDiff.comp ((Twist.smooth_f r).fderiv_right (by simp))).add contDiff_const

theorem block_bound (r : ℝ) (m : ℕ) :
    ∃ B, ∀ p, ‖iteratedFDeriv ℝ m (block r) p‖ ≤ B := by
  obtain ⟨B,h⟩ := frame_derivatives r m
  have sm := (Twist.smooth_f r).fderiv_right (m := ∞) (by simp)
  refine ⟨‖put‖ * B + ‖fixedBlock‖,fun p => ?_⟩
  have hh := (put.norm_iteratedFDeriv_comp_left (sm.contDiffAt (x := p))
    (n := m) (by simp)).trans (mul_le_mul_of_nonneg_left (h _) (norm_nonneg _))
  change ‖iteratedFDeriv ℝ m (fun x => put (fderiv ℝ (Twist.f r) x) + fixedBlock) p‖ ≤ _
  rcases Nat.eq_zero_or_pos m with rfl|hm
  · rw [norm_iteratedFDeriv_zero] at hh ⊢
    exact (norm_add_le _ _).trans (add_le_add hh le_rfl)
  rw [iteratedFDeriv_add_const_apply hm]
  exact hh.trans (le_add_of_nonneg_right (norm_nonneg _))

theorem increment_smooth (r : ℝ) (g : G) :
    ContDiff ℝ ∞ (Hull.increment e e (F r) g) := by
  have k : ContDiff ℝ ∞ e.product := smooth
  have sh := (smooth_F r).comp (k.comp ((contDiff_const (c := e.exp.symm g)).prodMk contDiff_id))
  have h := k.comp ((contDiff_const (c := e.exp.symm (F r g)⁻¹)).prodMk sh)
  unfold Hull.increment
  simpa only [Function.comp_def,ExpChart.product,e.exp.apply_symm_apply,id_eq] using h

theorem block_zero (r : ℝ) (w : Fin 0 → L) (g : G) :
    Hull.frame e e (F r) 0 w g = block r g.v := by
  rw [Hull.frame]
  apply ContinuousLinearMap.ext
  intro v
  have d := (hasDerivAt_id' (0:ℝ)).smul_const v
  rw [one_smul] at d
  have k := ((increment_smooth r g).differentiable (by simp) ((0:ℝ) • v)).hasFDerivAt
    |>.comp_hasDerivAt 0 d
  have h := speed r (Speed.line e g v 0)
  rw [block_apply]
  simp only [Function.comp_def,zero_smul] at k
  simp only [Speed,zero_smul,e.zero,mul_one,Function.comp_def] at h
  exact k.unique h

end QINilpotent.PaperI.Examples.Engel
