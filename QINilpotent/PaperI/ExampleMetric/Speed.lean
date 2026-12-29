module

public import QINilpotent.PaperI.ExampleMetric.Topology

/-! Integrating a bound for the left velocity. The upper right derivative of distance suffices. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Paths
open Module Set Filter Topology
open scoped ContDiff

open Geometry PaperII.Weak Metric
variable {G L : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    (e : ExpChart G L) {x y : G} {r s : ℝ}

def Speed (γ : ℝ → G) (t : ℝ) (v : L) :=
  HasDerivAt (fun s => e.exp.symm ((γ t)⁻¹ * γ s)) v t

theorem Speed.line (g : G) (v : L) (t : ℝ) : Speed e (fun s => g * e.exp (s • v)) t v := by
  show HasDerivAt _ _ _
  have he : (fun s : ℝ => e.exp.symm ((g * e.exp (t • v))⁻¹ * (g * e.exp (s • v)))) =
      fun s => (s-t) • v := by
    funext s
    rw [mul_inv_rev,mul_assoc,inv_mul_cancel_left,sub_eq_neg_add,e.exp.symm_apply_eq,
      e.line,neg_smul,e.neg]
  rw [he]
  simpa using ((hasDerivAt_id' t).sub_const t).smul_const v

variable [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    (law : smoothLaw e)

include law

theorem variation {γ : ℝ → G} {K : ℝ} (hc : Continuous γ)
    (hd : ∀ t, ∃ v, Speed e γ t v ∧ ‖v‖ ≤ K) :
    length e ((γ 0)⁻¹ * γ 1) ≤ K := by
  let f := fun t => length e ((γ 0)⁻¹ * γ t)
  have bound (t : ℝ) (_ : t ∈ Ico (0:ℝ) 1) (r : ℝ) (hr : K < r) :
      ∃ᶠ z in 𝓝[>] t, slope f t z < r := by
    obtain ⟨v,hv,hl⟩ := hd t
    have hh := hv.hasDerivWithinAt.liminf_right_norm_slope_le (hl.trans_lt hr)
    refine (hh.and_eventually self_mem_nhdsWithin).mono ?_
    rintro z ⟨hz,ht⟩
    have hp : 0 < z - t := sub_pos.mpr ht
    simp only [inv_mul_cancel,e.exp.symm_apply_eq.mpr e.zero.symm,sub_zero,
      Real.norm_of_nonneg hp.le] at hz
    have hh' := length_sub e ((γ 0)⁻¹ * γ t) ((γ 0)⁻¹ * γ z)
    rw [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] at hh'
    rw [slope_def_field,div_eq_inv_mul]
    exact (mul_le_mul_of_nonneg_left hh' (inv_pos.mpr hp).le).trans_lt hz
  have hf : Continuous f := (continuous_length e law).comp (continuous_const.mul hc)
  have hB (x : ℝ) (_ : x ∈ Ico (0:ℝ) 1) :
      HasDerivWithinAt (fun t => t*K) K (Ici x) x := by
    simpa using ((hasDerivAt_id' x).mul_const K).hasDerivWithinAt (s := Ici x)
  have h := image_le_of_liminf_slope_right_le_deriv_boundary hf.continuousOn
    (by simp [f]) (continuous_id.mul continuous_const).continuousOn hB bound
    (right_mem_Icc.mpr zero_le_one)
  simpa [f] using h

end QINilpotent.PaperI.Examples.Paths
