module

public import QINilpotent.PaperI.EstimateHeat.Scalar

/-! Uniform bounds on the two convolutions in the scalar estimate.
A polynomial change in the primitive costs only a polynomial factor in
the final majorant. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff SchwartzMap

namespace Heat
open Operator
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [FiniteDimensional ℝ L] [IsTopologicalGroup G] {c : ℕ}
    (C : CentralFiltration e c)
    (A : GradedScale e)
    [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsAddHaarMeasure ν]
    {q : ℝ} (hq : 1 < q) {d : ℕ}
    {Ω : Type*} {z : Ω → ℝ} {K : Set L}

theorem sweep_bounds (m : ℕ) {g : Ω → 𝓢(L, ℝ)}
    (hg : Rapid z (fun t => (g t : L → ℝ))) (hK : IsCompact K) :
    ∃ b : ℕ, ∀ φ : Kernel e, Supported K φ → SmallTest b 1 φ → ∀ t r,
      JetBound m ((2+|z t|)^b) (sweep C A ν false r (g t) (asSchwartz φ)) ∧
      JetBound m ((2+|z t|)^b) (sweep C A ν true r (asSchwartz φ) (g t)) := by
  let Z (p : Ω × ℝ) := z p.1
  let small (p : Ω × ℝ) (φ : Kernel e) :=
    (sweep C A ν false p.2 (g p.1) (asSchwartz φ) : L → ℝ)
  let large (p : Ω × ℝ) (φ : Kernel e) :=
    (sweep C A ν true p.2 (asSchwartz φ) (g p.1) : L → ℝ)
  obtain ⟨b,hb⟩ := uniform_test Z small hK m (fun i s h =>
    rapid_sweep C A ν false (f := fun j => g (i j).1) (g := fun j => asSchwartz (s j))
      (hg.reindex fun j => (i j).1) (h.enlarge _) (fun j => (i j).2))
  obtain ⟨d,hd⟩ := uniform_test Z large hK m (fun i s h =>
    rapid_sweep C A ν true (f := fun j => asSchwartz (s j)) (g := fun j => g (i j).1)
      (h.enlarge _) (hg.reindex fun j => (i j).1) (fun j => (i j).2))
  refine ⟨max b d,fun φ hs ht t r => ?_⟩
  have pos : 1 ≤ 2+|z t| := by linarith [abs_nonneg (z t)]
  exact ⟨(hb (t,r) _ hs (ht.mono (le_max_left _ _) le_rfl)).weaken le_rfl
      (pow_le_pow_right₀ pos (le_max_left _ _)),
    (hd (t,r) _ hs (ht.mono (le_max_right _ _) le_rfl)).weaken le_rfl
      (pow_le_pow_right₀ pos (le_max_right _ _))⟩

end Heat

end QINilpotent.PaperI.Estimates
