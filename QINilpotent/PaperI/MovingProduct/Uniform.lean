module

public import QINilpotent.PaperI.MovingProduct.Envelope

/-! A common envelope for any finite list of ordered readings, independent of the member of the family. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric Measure
open scoped NNReal

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n : ℕ} (W : Free.Model V n)
    [MeasurableSpace W.G] [BorelSpace W.G] (μ : Measure W.G)
    [IsHaarMeasure μ] [IsInvInvariant μ] [IsMulRightInvariant μ]

variable {ι J : Type*} [Fintype ι] [LinearOrder ι] [Fintype J] [FiniteDimensional ℝ V]
    (b : Basis J ℝ V) (w : ι → J) (φ : Mollifier W.e μ)
    (F : ℕ → ι → W.G → ℝ) {ν : ℝ} (hp : 0 < ν) (hn : ν < 1)
    (lip : ∀ i, ∃ K : ℝ≥0, ∀ k, LipschitzWith K (F k i))
    (slow : ∀ i j, i < j → ∃ B : ℝ, 0 ≤ B ∧ ∀ k, ∃ a : ℝ, Slow W b (w j) (F k i) a ν B)

include hp hn lip slow

theorem uniform_bounds :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ k, Bounds W μ φ.test (fun i => b (w i)) (F k) (gain n ν) K := by
  choose L hL using lip
  choose A a₀ a using fun i => smoothAt_linear W μ φ.test (L i)
  choose C c₀ c using fun i => grad_bound W μ φ.test (b (w i)) (L i)
  choose D d₀ d using fun z : ι × ι =>
    mixed_bound W μ φ.test (b (w z.1)) (b (w z.2)) (L z.1)
  have imp (z : ι × ι) : ∃ T : ℝ, 0 ≤ T ∧ (z.1 < z.2 → ∀ k r, 1 ≤ r → ∀ x,
      |mixed W μ φ.test r (b (w z.1)) (b (w z.2)) (F k z.1) x| ≤ T / r^(1+gain n ν)) := by
    by_cases h : z.1 < z.2
    · obtain ⟨B,hB,g⟩ := slow _ _ h
      obtain ⟨T,hT,t⟩ := mixed_strict W μ b (w z.2) φ.test (b (w z.1)) hp hn hB (L z.1)
      refine ⟨T,hT,fun _ k => ?_⟩
      obtain ⟨a,ha⟩ := g k
      exact t (hL _ k) ha
    · exact ⟨0,le_rfl,fun ht => (h ht).elim⟩
  choose T t₀ t using imp
  obtain ⟨E,hE,h⟩ := upper_constant (fun i => A i + C i)
  obtain ⟨R,hR,m⟩ := upper_constant (fun z => D z + T z)
  have r₀ := zero_le_one.trans hR
  have e₀ := zero_le_one.trans hE
  refine ⟨E+R,le_add_of_le_of_nonneg hE r₀,fun k =>
    ⟨gain_pos _ hp,le_add_of_le_of_nonneg hE r₀,fun i => (hL i k).continuous,?_,?_,?_,?_⟩⟩
  · intro i r hr x
    have est := a i (hL _ k) (zero_lt_one.trans_le hr) x
    rw [φ.mass,one_mul] at est
    exact est.trans (mul_le_mul_of_nonneg_right (by linarith [h i,c₀ i]) (zero_le_one.trans hr))
  · intro i r hr x
    exact (c i (hL _ k) (zero_lt_one.trans_le hr) x).trans (by linarith [h i,a₀ i])
  · intro i j r hr x
    exact (d (i,j) (hL _ k) (zero_lt_one.trans_le hr) x).trans
      (div_le_div_of_nonneg_right (by linarith [m (i,j),t₀ (i,j)]) (zero_le_one.trans hr))
  · intro i j hlt r hr x
    exact (t (i,j) hlt k _ hr x).trans
      (div_le_div_of_nonneg_right (by linarith [m (i,j),d₀ (i,j)])
        (Real.rpow_nonneg (zero_le_one.trans hr) _))

end QINilpotent.PaperI.Moving
