module

public import QINilpotent.PaperI.LoopLength.Scale
public import QINilpotent.PaperI.LoopLength.Derived

/-! Intrinsic word estimates along dilated boxes and degree-two rays. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {c : ℕ} (F : Geometry.Free.Model V c)
    [FiniteDimensional ℝ V]
    {w : F.G → ℝ≥0∞ → ℝ} {a : ℝ} {Z : F.L}

theorem power_scale (ha : 0 ≤ a) (h : WordPower w a)
    {B : Set F.G} (hB : IsCompact B) :
    ∃ K : ℝ≥0∞ → ℝ, Allowance K ∧
      ∀ s : ℝ, 1 ≤ s → ∀ g ∈ B, ∀ p : ℝ≥0∞, 2 ≤ p → p ≠ ∞ →
        w (F.D.δ s g) p ≤ K p * s^a := by
  let v := finBasis ℝ V
  obtain ⟨k,hk,hb⟩ := scaled_box F v hB
  obtain ⟨K,hK,hw⟩ := h _ (compact_steps (e := F.e) (w := fun j => F.i (v j)))
  refine ⟨_,hK.scale (by positivity : 0 ≤ ((k:ℝ)*2)^a),fun s hs g hg p hp ht => ?_⟩
  have hn := Nat.ceil_pos.mpr (by linarith : 0 < s)
  have hc : (⌈s⌉₊:ℝ) ≤ 2*s := by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ s)]
  refine (hw _ (Nat.mul_pos hk hn) _ (hb s hs g hg) p hp ht).trans ?_
  rw [Nat.cast_mul,mul_comm _ (K p),mul_assoc,← Real.mul_rpow (by positivity) (by linarith),
    mul_assoc]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
    (mul_le_mul_of_nonneg_left hc (by positivity)) ha) (hK.nonneg _)

omit [FiniteDimensional ℝ V] in
theorem second_scale (hz : Z ∈ stratum F.e F.i 1) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    F.e.exp (t • Z) = F.D.δ s (F.e.exp ((t / s^2) • Z)) := by
  rw [← F.D.linear_exp _ hs,map_smul (F.D.linear _ s),F.H.weight hz hs,smul_smul,div_mul_cancel₀ _ (by positivity)]

theorem second_power (hz : Z ∈ stratum F.e F.i 1)
    (ha : 0 ≤ a) (h : WordPower w a) : RayPower F.e w Z (a / 2) := by
  let f := fun t : ℝ => F.e.exp (t • Z)
  have hc : Continuous f := F.e.exp.continuous.comp (continuous_id.smul continuous_const)
  obtain ⟨K,hK,hh⟩ := power_scale F ha h (isCompact_Icc.image hc : IsCompact (f '' Icc (-1) 1))
  refine ⟨K,hK,fun R hR t ht p hp he => ?_⟩
  have hR' : 0 < R := by linarith
  have hs := Real.one_le_sqrt.mpr hR
  rw [second_scale F hz (Real.sqrt_pos.mpr hR') t]
  have hu : t / (√R)^2 ∈ Icc (-1:ℝ) 1 := by
    rw [Set.mem_Icc,← abs_le,Real.sq_sqrt hR'.le,abs_div,abs_of_pos hR']
    exact (div_le_one hR').mpr ht
  have hi := hh _ hs _ (mem_image_of_mem f hu) p hp he
  have heq : (√R)^a = R^(a/2) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hR'.le,show 1/2*a = a/2 by ring]
  rwa [heq] at hi

end QINilpotent.PaperI.Loops
