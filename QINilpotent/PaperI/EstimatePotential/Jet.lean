module

public import QINilpotent.PaperI.EstimateHeat.Tail

/-! A single continuous Schwartz seminorm for the weighted integral bound. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped SchwartzMap

namespace Potential

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]

noncomputable def normAt (m : ℕ) (f : 𝓢(L, ℝ)) : ℝ :=
  2^m * ((Finset.Iic (m,0)).sup (fun x : ℕ × ℕ => SchwartzMap.seminorm ℝ x.1 x.2)) f

theorem normAt_zero (m : ℕ) : normAt m (0 : 𝓢(L, ℝ)) = 0 := by
  simp [normAt]

theorem normAt_continuous (m : ℕ) : Continuous (normAt (L := L) m) :=
  ((schwartz_withSeminorms ℝ L ℝ).continuous_finsetSup_seminorm
    (Finset.Iic (m,0))).const_mul (2^m)

theorem weighted (m : ℕ) (f : 𝓢(L, ℝ)) (x : L) :
    (1+‖x‖)^m * ‖f x‖ ≤ normAt m f := by
  have b := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
    (m := (m,0)) (k := m) (n := 0) le_rfl le_rfl f x
  rw [norm_iteratedFDeriv_zero] at b
  exact b

theorem jet {m : ℕ} {f : 𝓢(L, ℝ)} {B : ℝ} (hb : 0 < B) (hf : JetBound m B f) :
    normAt m f ≤ 2^m * B := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine Seminorm.finset_sup_apply_le hb.le ?_
  rintro ⟨k,j⟩ h
  have hkj : k ≤ m ∧ j ≤ 0 := Finset.mem_Iic.mp h
  refine SchwartzMap.seminorm_le_bound ℝ k j f hb.le fun x => ?_
  have hpow : ‖x‖^k ≤ (1+‖x‖)^m :=
    (pow_le_pow_left₀ (norm_nonneg _) (by simp : ‖x‖ ≤ 1 + ‖x‖) k).trans
      (pow_le_pow_right₀ (by simp) hkj.1)
  exact (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans (hf j (by omega) x)

theorem orderAt {m : ℕ} {u : 𝓢(L, ℝ) →L[ℝ] ℝ} {D : ℝ}
    (hu : ∀ f, |u f| ≤ normAt m f * D) : Heat.OrderAt m u := by
  refine ⟨2^m * (1+|D|),by positivity,fun f B hb hf => (hu f).trans ?_⟩
  have nn : 0 ≤ normAt m f := le_trans (by positivity) (weighted m f 0)
  calc
    _ ≤ normAt m f * (1+|D|) :=
      mul_le_mul_of_nonneg_left ((le_abs_self D).trans (by simp)) nn
    _ ≤ (2^m * B) * (1+|D|) := mul_le_mul_of_nonneg_right (jet hb hf) (by positivity)
    _ = _ := by ring

end Potential

end QINilpotent.PaperI.Estimates
