module

public import QINilpotent.PaperI.DetectScales.Discard

/-! Shrinking the positive gain to the exponent of the exceptional probability makes its moment cost linear in p. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : ℝ≥0∞} {B C R h a : ℝ} {S : Set Ω}

theorem real_allowance : Allowance ENNReal.toReal := by
  refine ⟨fun _ => ENNReal.toReal_nonneg,1,1,zero_le_one,fun p _ _ => ?_⟩
  simp

theorem GoodSets.moment {P : ℕ → ℝ → Ω → Prop} (A : GoodSets μ P) {g : ℝ → Ω → ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hh : 0 < h)
    (all : ∀ l, 1 ≤ l → ∀ ω, |g l ω| ≤ B * l)
    (good : ∀ᶠ l : ℝ in atTop, ∀ ω ∈ A.good (height l), |g l ω| ≤ C * l^(1-h)) :
    Below 1 (fun r p => lpNorm (g r) p μ) := by
  let d := min 1 (min h (2/3*A.η))
  have hd : 0 < d := lt_min zero_lt_one (lt_min hh (by have := A.pos; positivity))
  have dl : d ≤ 1 := min_le_left _ _
  have dh := (min_le_right 1 _).trans (min_le_left h (2/3*A.η))
  have da : d ≤ 2/3*A.η := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨L,hL⟩ := eventually_atTop.1
    ((good.and (height_large.eventually A.small)).and (eventually_ge_atTop (1:ℝ)))
  have lpos : 0 ≤ L := zero_le_one.trans (hL L le_rfl).2
  refine ⟨1-d,by linarith,_,((Allowance.const C hC).add (real_allowance.scale hB)).add
    (.const (B*L) (by positivity)),fun r hr p hp ht => ?_⟩
  have hr' := zero_lt_one.trans_le hr
  have hp' : 1 ≤ p := le_trans (by norm_num : (1:ℝ≥0∞) ≤ 2) hp
  have hn := (zero_lt_one.trans_le hp').ne'
  have ht' := ENNReal.toReal_pos hn ht
  rw [add_mul]
  rcases le_total L r with hl|hl
  · have ⟨⟨gm,sm⟩,_⟩ := hL r hl
    rw [height,← Real.rpow_mul hr'.le] at sm
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [add_mul,mul_assoc B]
    have b := discard_bound (μ := μ) (A.meas _) (by positivity) (by positivity)
      (all r hr) gm hp' ht
    rw [mul_assoc B] at b
    exact b.trans (add_le_add (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hr (sub_le_sub le_rfl dh)) hC)
      (mul_le_mul_of_nonneg_left (discard_tail hr da ht' sm) hB))
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    have k := lpNorm_mono_real (f := g r) (memLp_const (p := p) (μ := μ) (B*r))
      (fun ω => by rw [Real.norm_eq_abs]; exact all r hr ω)
    rw [lpNorm_const' hn ht,Real.norm_of_nonneg (by positivity : 0 ≤ B*r),
      probReal_univ,Real.one_rpow,mul_one] at k
    exact k.trans ((mul_le_mul_of_nonneg_left hl hB).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hr (by linarith))))

end QINilpotent.PaperI.Geometry
