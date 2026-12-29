module

public import QINilpotent.PaperI.LoopLength.Power

/-! Subquadratic growth on words gives a sublinear estimate on any second-stratum ray. -/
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

def Subquadratic {G : Type*} [Group G] [TopologicalSpace G] (w : G → ℝ≥0∞ → ℝ) :=
  ∀ B : Set G, IsCompact B → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∀ g ∈ B ^ n, w g 2 ≤ ε * (n:ℝ)^2

theorem second_little (hz : Z ∈ stratum F.e F.i 1)
    (h : Subquadratic w) : LittleRay F.e Z w := by
  let v := finBasis ℝ V
  obtain ⟨k,hk,hb⟩ := scaled_box F v (isCompact_singleton (x := F.e.exp Z))
  intro ε he
  let M := (k:ℝ) * 2
  have hm : 0 < M := by unfold M; positivity
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (h _ (compact_steps (e := F.e) (w := fun j => F.i (v j)))
      (ε / M^2) (by positivity))
  filter_upwards [eventually_ge_atTop ((N:ℝ)^2),eventually_ge_atTop 1] with t ht ht'
  have ht0 : 0 < t := by linarith
  have hs := Real.one_le_sqrt.mpr ht'
  have hn : N ≤ ⌈√t⌉₊ := by
    exact_mod_cast (Real.le_sqrt_of_sq_le ht).trans (Nat.le_ceil _)
  have hc : (⌈√t⌉₊:ℝ) ≤ 2*√t := by linarith [Nat.ceil_lt_add_one (Real.sqrt_nonneg t)]
  rw [second_scale F hz (Real.sqrt_pos.mpr ht0) t,Real.sq_sqrt ht0.le,div_self ht0.ne',one_smul]
  refine (hN _ (hn.trans (Nat.le_mul_of_pos_left _ hk))
    _ (hb _ hs _ (mem_singleton _))).trans ?_
  have hu : ((k*⌈√t⌉₊:ℕ):ℝ) ≤ M * √t := by
    unfold M
    rw [Nat.cast_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left hc (by positivity)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu 2)
    (by positivity : 0 ≤ ε / M^2)).trans ?_
  rw [mul_pow M (√t),Real.sq_sqrt ht0.le,← mul_assoc,div_mul_cancel₀ _ (by positivity)]

end QINilpotent.PaperI.Loops
