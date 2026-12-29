module

public import QINilpotent.PaperI.ExampleEngel.Central

/-! Scaling the auxiliary plane preserves every graded bracket. On Lie brackets the failure is precisely one central term. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Engel
open Module Set Filter Topology
open scoped ContDiff
open Heis (Plane area)

open Scaling

noncomputable def scale (r : ℝ) : L →ₗ[ℝ] L where
  toFun v := ((v.1.1,r • v.1.2),v.2)
  map_add' v w := by simp [smul_add]
  map_smul' t v := by simp [smul_comm r t]

theorem scale_inv {r : ℝ} (hr : r ≠ 0) (v : L) : scale r⁻¹ (scale r v) = v := by
  simp [scale,inv_smul_smul₀ hr]

noncomputable def graded (r : ℝ) (hr : r ≠ 0) : L ≃ₗ[ℝ] L where
  toLinearMap := scale r
  invFun := scale r⁻¹
  left_inv := scale_inv hr
  right_inv v := by simp [scale,smul_inv_smul₀ hr]

theorem defect (r : ℝ) (v w : L) :
    e.ad (scale r v) (scale r w) - scale r (e.ad v w) =
      ((r^2-1)*area v.1.2 w.1.2) • Z := by
  ext <;> simp [ad,bracket,area,scale,Z]; ring

theorem graded_layers (r : ℝ) (hr : r ≠ 0) (i : ℕ) (v : L) :
    graded r hr v ∈ series C i ↔ v ∈ series C i := by
  by_cases hi : i = 0
  · subst i; exact iff_of_true trivial trivial
  have le : series C i ≤ second := series_second ▸
    (intrinsic C).nested (show 1 ≤ i by omega)
  constructor
  · intro h
    have hh := (mem_second _).mp (le h)
    have h₀ : v.1 = 0 := by
      have hh' : (v.1.1,r • v.1.2) = 0 := hh
      simpa [Prod.ext_iff,hr] using hh'
    rwa [show graded r hr v = v by change scale r v = v; ext <;> simp [scale,h₀]] at h
  intro h
  have hh := (mem_second _).mp (le h)
  rwa [show graded r hr v = v by change scale r v = v; ext <;> simp [scale,hh]]

theorem graded_bracket (r : ℝ) (hr : r ≠ 0) (i j : ℕ) {v w : L}
    (hv : v ∈ series C i) (hw : w ∈ series C j) :
    e.ad (graded r hr v) (graded r hr w) - graded r hr (e.ad v w) ∈ series C (i+j+2) := by
  change e.ad (scale r v) (scale r w) - scale r (e.ad v w) ∈ _
  rw [defect]
  by_cases hi : i = 0
  · by_cases hj : j = 0
    · subst i j
      rw [show 0+0+2=2 from rfl,series_third]
      exact Submodule.smul_mem _ _ (show Z ∈ third from ⟨rfl,rfl⟩)
    have h : w ∈ second := series_second ▸
      (intrinsic C).nested (show 1 ≤ j by omega) hw
    simp [area,(mem_second _).mp h]
  have h : v ∈ second := series_second ▸ (intrinsic C).nested (show 1 ≤ i by omega) hv
  simp [area,(mem_second _).mp h]

end QINilpotent.PaperI.Examples.Engel
