module

public import QINilpotent.PaperI.DetectRays.Ends

/-! A sublinear scalar norm with a strict estimate for dyadic chord differences has a strict power bound itself. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric
open Cuts PaperII.Weak

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {g k : ℝ → Ω → ℝ} {a : ℝ} {z : Ω → ℝ} {σ : ℝ → Ω → Ω}

theorem ChordSmall.gain (h : ChordSmall μ g) (m : ∀ t, HasMoments μ (g t))
    (little : Little (fun t p => lpNorm (g t) p μ)) :
    Below 1 (fun t p => lpNorm (g t) p μ) := by
  apply little.gain (show (1:ℝ) < 2 by norm_num)
  unfold ChordSmall at h
  apply h.mono
  intro r _ p hp ht
  have hp' : 1 ≤ p := le_trans (by norm_num) hp
  let u := fun ω => (2:ℝ) • g r ω
  let v := g (2*r)
  have hu : MemLp u p μ := (m r p ht).const_smul (2:ℝ)
  have hv : MemLp v p μ := m _ p ht
  have eq : lpNorm u p μ = 2 * lpNorm (g r) p μ :=
    (lp_scalar p 2 (g r)).trans (by rw [abs_of_pos (by norm_num : (0:ℝ) < 2)])
  change |2 * lpNorm (g r) p μ - lpNorm v p μ| ≤ lpNorm (u - v) p μ
  rw [← eq,abs_le]
  constructor
  · linarith [lpNorm_le_lpNorm_add_lpNorm_sub (f := v) hu hp']
  · linarith [lpNorm_le_lpNorm_add_lpNorm_sub' (f := u) hv hp']

end QINilpotent.PaperI.Geometry
