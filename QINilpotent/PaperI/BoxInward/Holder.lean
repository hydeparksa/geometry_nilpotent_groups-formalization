module

public import QINilpotent.PaperI.BoxInward.Interpolation

/-! The divided displacements have a uniform eventual Hölder estimate on each fixed ball for the ordinary metric. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c) [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
variable {Z ι : Type*} [AddCommGroup Z] [Module ℝ Z]
    {τ : Triple V Z} (f : Flag.Frame τ ι)
variable {Ω : Type*}
variable (M : Family G V Ω) {H} (U : Substitution H)
variable (Q : Set G) {κ σ d C K R : ℝ} {m n j : ℕ}
variable {f M U Q}
variable {a h ρ E : ℝ}
variable [Fintype ι]
variable (z : ∀ n : ℕ, Record f M U Q κ σ C n)
variable [IsIsometricSMul G G]

theorem Box.holder (q : Box f U Q) (hs : σ ≤ 1) (hk : κ ≤ 1/5) (R : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, ∀ {x y : G}, dist 1 x ≤ R → dist 1 y ≤ R →
      dist ((z n).u x) ((z n).u y) ≤ B * (dist x y)^(2/3:ℝ) := by
  obtain ⟨ρ,hp,b⟩ := q.fits
  obtain ⟨K,hK,scales⟩ := q.scales z b hp hs hk R
  obtain ⟨A,hA,bound⟩ := q.local_bound z b hp hs R
  refine ⟨max (K*16 / ρ^(2/3:ℝ)) ((A+A) / ρ^(2/3:ℝ)),by positivity,?_⟩
  filter_upwards [scales,bound] with n hn hb x y hx hy
  rw [dist_comm,dist_eq_norm]
  rcases eq_or_ne x y with rfl|hne
  · rw [sub_self,norm_zero]
    positivity
  rcases le_total (dist x y) ρ with h|h
  · refine (inward_interpolation (dist_pos.mpr hne) h hK ?_).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    intro j hj
    have d := dist_mul_left x 1 (x⁻¹*y)
    rw [mul_one,mul_inv_cancel_left] at d
    have v := hn hx j (d.ge.trans hj)
    rwa [mul_inv_cancel_left] at v
  · refine (norm_sub_le _ _).trans ((add_le_add (hb hy) (hb hx)).trans ?_)
    have d := Real.rpow_le_rpow hp.le h (by norm_num : (0:ℝ) ≤ 2/3)
    refine le_trans ?_ (mul_le_mul (le_max_right _ _) d (by positivity) (by positivity))
    rw [div_mul_cancel₀ _ (by positivity)]

end QINilpotent.PaperI.Geometry
