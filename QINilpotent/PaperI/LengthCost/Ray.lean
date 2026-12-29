module

public import QINilpotent.PaperI.LengthCost.Group

/-! A power on a flow controls both signs and all shorter lengths. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {G : Type*} [Group G] {D : Subgroup G} {w : G → ℝ≥0∞ → ℝ} (l : Length D w)
variable [TopologicalSpace G] [IsTopologicalGroup G] {L : Type*}
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ}
    (C : CentralFiltration e c)
    {U : Submodule ℝ L} (m : e.matches D U) {x y : L} {a b h q : ℝ}

def RayPower (e : ExpChart G L) (w : G → ℝ≥0∞ → ℝ) (x : L) (a : ℝ) :=
  ∃ K : ℝ≥0∞ → ℝ, Allowance K ∧
    ∀ R : ℝ, 1 ≤ R → ∀ t : ℝ, |t| ≤ R → ∀ p : ℝ≥0∞, 2 ≤ p → p ≠ ∞ →
      w (e.exp (t • x)) p ≤ K p * R ^ a

def RayGain (e : ExpChart G L) (w : G → ℝ≥0∞ → ℝ) (x : L) :=
  ∃ a : ℝ, 0 ≤ a ∧ a < 1 ∧ RayPower e w x a

omit [IsTopologicalGroup G] in
theorem RayPower.raise (hf : RayPower e w x a) (ha : a ≤ b) : RayPower e w x b := by
  obtain ⟨K,hK,hh⟩ := hf
  exact ⟨K,hK,fun r hr t ht p hp he => (hh _ hr _ ht p hp he).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr ha) (hK.nonneg _))⟩

omit [IsTopologicalGroup G] in
theorem RayPower.cost (hf : RayPower e w x a) (hb : 0 ≤ b) (A : ℝ)
    {t : ℝ → ℝ} (ht : ∀ r : ℝ, 1 ≤ r → |t r| ≤ A * r^b) :
    Cost (b*a) (fun r => w (e.exp (t r • x))) := by
  obtain ⟨K,hK,hh⟩ := hf
  let B := max 1 A
  have hB : 1 ≤ B := le_max_left _ _
  have hb' : 0 < B := by linarith
  refine ⟨_,hK.scale (Real.rpow_nonneg hb'.le a),fun r hr p hp he => ?_⟩
  have hi := Real.one_le_rpow hr hb
  have ht' := (ht r hr).trans (mul_le_mul_of_nonneg_right
    (show A ≤ B from le_max_right _ _) (by linarith))
  have hs := hh _ (one_le_mul_of_one_le_of_one_le hB hi) _ ht' p hp he
  rw [Real.mul_rpow hb'.le (by linarith),← Real.rpow_mul (by linarith : 0 ≤ r),
    ← mul_assoc,mul_comm (K p)] at hs
  exact hs

include l m in
omit [IsTopologicalGroup G] in
theorem Length.gain (hx : x ∈ U) (raw : RayPower e w x 1)
    (test : Below 1 (fun t => w (e.exp (t • x)))) : RayGain e w x := by
  obtain ⟨a,ha,ha',hh⟩ := test.ratio zero_lt_one
  rw [one_mul] at hh
  obtain ⟨K,hK,hf⟩ := hh
  obtain ⟨B,hB,hb⟩ := raw
  refine ⟨a,ha,ha',_,hB.add hK,fun r hr t ht p hp he => ?_⟩
  rw [add_mul]
  have hi := Real.one_le_rpow hr ha
  by_cases h : 1 ≤ |t|
  · have eq : w (e.exp (t • x)) p = w (e.exp (|t| • x)) p := by
      rcases le_total 0 t with hh | hh
      · rw [abs_of_nonneg hh]
      · rw [abs_of_nonpos hh,neg_smul,e.neg,l.inv ((m _).mpr (U.smul_mem t hx)) _ hp he]
    rw [eq]
    exact ((hf _ h _ hp he).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) ht ha) (hK.nonneg p))).trans
      (le_add_of_nonneg_left (mul_nonneg (hB.nonneg p) (by linarith)))
  · have hk := hb 1 le_rfl _ (le_of_not_ge h) p hp he
    rw [Real.one_rpow,mul_one] at hk
    exact (hk.trans (le_mul_of_one_le_right (hB.nonneg _) hi)).trans
      (le_add_of_nonneg_right (mul_nonneg (hK.nonneg p) (by linarith)))

end QINilpotent.PaperI.Scaling
