module

public import QINilpotent.PaperI.WordRates.Polynomial
public import QINilpotent.PaperI.PathStable.Compare
public import QINilpotent.PaperI.ScaleLayers.Triangular

/-! The radius is a free parameter. A power bound is equivalent to a uniform bound after dividing by the indicated power. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {r : I → ℝ} {a : ℝ} {E : Type*} [AddCommGroup E] [Module ℝ E]

structure AtScale (r : I → ℝ) where
  i : I
  R : ℝ
  one : 1 ≤ R
  le : r i ≤ R

theorem AtScale.pos (z : AtScale r) : 0 < z.R := zero_lt_one.trans_le z.one

theorem uniform_at_scale {x : I → Ω → E} (k : ℕ) :
    Growth μ r (k : ℝ) x ↔ Growth μ (fun _ : AtScale r => 0) 0
      (fun z ω => z.R⁻¹ ^ k • x z.i ω) := by
  constructor
  · intro h l
    obtain ⟨K,hK,b⟩ := (h l).estimate
    simp only [map_smul]
    refine ⟨fun z p ht => ((h l).all z.i p ht).const_smul (z.R⁻¹ ^ k),K,hK,
      fun z _ _ _ p hp ht => ?_⟩
    have hz := z.pos
    rw [lp_scalar,abs_of_pos (by positivity),Real.rpow_zero,mul_one,inv_pow,
      inv_mul_le_iff₀ (by positivity),mul_comm]
    simpa only [Real.rpow_natCast] using b z.i z.R z.one z.le p hp ht
  · intro h l
    have t := h l
    simp only [map_smul] at t
    obtain ⟨K,hK,b⟩ := t.estimate
    refine ⟨?_,K,hK,fun i R hR hi p hp ht => ?_⟩
    · intro i p ht
      let z : AtScale r := ⟨i,max 1 (r i),le_max_left _ _,le_max_right _ _⟩
      have hz := z.pos
      have m := (t.all z p ht).const_smul (z.R ^ k)
      simpa only [Pi.smul_def,smul_smul,inv_pow,mul_inv_cancel₀ (pow_ne_zero k hz.ne'),
        one_smul] using m
    · let z : AtScale r := ⟨i,R,hR,hi⟩
      have m := b z 1 le_rfl zero_le_one p hp ht
      have hz := z.pos
      rw [lp_scalar,abs_of_pos (by positivity),Real.rpow_zero,mul_one,inv_pow,
        inv_mul_le_iff₀ (by positivity),mul_comm] at m
      rw [Real.rpow_natCast]
      exact m

end QINilpotent.PaperI.Geometry
