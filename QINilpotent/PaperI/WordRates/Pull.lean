module

public import QINilpotent.PaperI.WordRates.Letters

/-! A word power on a subgroup restricts to a uniform moment bound along the free words. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    {D : Dilations G} {K J : ℝ≥0}
variable {L V : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {c : ℕ} (H : Stratified e D i c)
    [FiniteDimensional ℝ L]
    [FiniteDimensional ℝ V]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {A : Type*} [Group A] [TopologicalSpace A] {u : G →* A} (hu : Continuous u)
    {a : ℝ} (ha : 0 ≤ a)

include hu ha in
theorem pull_power {f : List V → Ω → ℝ} {w : A → ℝ≥0∞ → ℝ}
    (m : ∀ v, HasMoments μ (f v)) (h : WordPower w a)
    (b : ∀ v, ∀ p : ℝ≥0∞, 2 ≤ p → p ≠ ∞ → lpNorm (f v) p μ ≤ w (u (wordPoint H v)) p) :
    WithPower μ wordCost a f := by
  obtain ⟨B,hB,k⟩ := word_compact H
  obtain ⟨K,hK,g⟩ := h _ (hB.image hu)
  refine ⟨m,_,hK.scale (by positivity : 0 ≤ (2:ℝ) ^ a),fun v R hR hv p hp ht => ?_⟩
  have hn := Nat.ceil_pos.mpr (by linarith : 0 < R)
  have he : u (wordPoint H v) ∈ (u '' B)^⌈R⌉₊ := by
    rw [← Set.image_pow]
    exact mem_image_of_mem u (k _ hn _ (hv.trans (Nat.le_ceil R)))
  have hb : (⌈R⌉₊:ℝ) ≤ 2*R := by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ R)]
  refine (b v p hp ht).trans ((g _ hn _ he p hp ht).trans ?_)
  rw [mul_comm _ (K p),mul_assoc,← Real.mul_rpow (by norm_num) (by linarith)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hb ha) (hK.nonneg _)

include hu ha in
theorem pull_on {f : List V → Ω → ℝ} {w : A → ℝ≥0∞ → ℝ} {Y : Subgroup A}
    (hy : ∀ x, u x ∈ Y) (m : ∀ v, HasMoments μ (f v)) (h : PowerOn Y w a)
    (b : ∀ v, ∀ p : ℝ≥0∞, 2 ≤ p → p ≠ ∞ → lpNorm (f v) p μ ≤ w (u (wordPoint H v)) p) :
    WithPower μ wordCost a f :=
  pull_power H (u := u.codRestrict Y hy) (hu.subtype_mk _) ha m h b

end QINilpotent.PaperI.Geometry
