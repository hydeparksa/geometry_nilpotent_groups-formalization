module

public import QINilpotent.PaperI.ExampleStrips.Times

/-! A bounded Lipschitz strip profile gives the corresponding Hölder estimate on every dilated strip, including its zero extension. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Strips
open Module Set Filter Topology
open Heis Contact Paths MeasureTheory Cuts Mark Real
open Threshold.Strips (Law)
open scoped RealInnerProductSpace ENNReal NNReal

theorem modulus : ∃ K : ℝ, 0 < K ∧ ∀ t, |t| ≤ Waves.strip.time → ∀ p q,
    ‖Waves.strip.field t p - Waves.strip.field t q‖ ≤ K * min 1 ‖p-q‖ := by
  obtain ⟨A,hA,h⟩ := Waves.strip.packet.bounded
  obtain ⟨B,hB,b⟩ := Waves.strip.packet.diff.bounded
  refine ⟨2*A+B,by linarith,fun t ht p q => ?_⟩
  have he := ht.trans (Waves.strip.time_le.trans Waves.strip.ε_le)
  have hc := (Waves.strip.packet.slice (Waves.strip.packet.shrunk he)).smooth
  rw [mul_min_of_nonneg _ _ (by linarith)]
  refine le_min ((norm_sub_le _ _).trans (by linarith [h t he p,h t he q])) ?_
  have h' := (convex_univ (𝕜 := ℝ) (E := Plane)).norm_image_sub_le_of_norm_fderiv_le
    (f := Waves.strip.field t) (fun u _ => hc.differentiable (by simp) u)
    (fun p _ => b t he p) (mem_univ q) (mem_univ p)
  exact h'.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

theorem interpolation {r R a : ℝ} (hr : 0 < r) (hR : 0 < R) (lo : 0 ≤ a) (hi : a ≤ 1) :
    R * R ^ (-a) * min 1 (r/R) ≤ r ^ (1-a) := by
  rcases le_total R r with h|h
  · rw [min_eq_left ((one_le_div hR).mpr h),mul_one,mul_comm,
      ← Real.rpow_add_one hR.ne',show -a + 1 = 1-a by ring]
    exact Real.rpow_le_rpow hR.le h (by linarith)
  rw [min_eq_right ((div_le_one hR).mpr h),show 1-a = -a + 1 by ring,Real.rpow_add_one hr.ne',
    show R * R ^ (-a) * (r/R) = R ^ (-a) * r by field_simp]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hr h (by linarith)) hr.le

noncomputable def plane (g : H) : Plane := (g.x,g.y)

theorem phase_dist (A : Tile Waves.strip) (g : H) :
    ‖A.phase g - A.phase 1‖ ≤ length e g / A.R := by
  have he : A.phase g - A.phase 1 = A.R⁻¹ • plane g := by
    ext <;> simp [Tile.phase,Recipe.phase,Waves.strip,Tile.chart,Tile.edge,plane]
  rw [he,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr A.pos.le),div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr A.pos.le)
  rw [Prod.norm_def]
  exact max_le (by simpa [plane] using (Heis.horizontal g).1)
    (by simpa [plane] using (Heis.horizontal g).2)

theorem plane_inc (A : Tile Waves.strip) (g : H) :
    plane (A.increment g) = A.R • A.t • Waves.strip.field A.t (A.phase g) := rfl

end QINilpotent.PaperI.Examples.Strips
