module

public import QINilpotent.PaperII.AuditMetric.Comparison

/-! A change of time by a monotone contraction preserves absolute
continuity. The three changes used below are stopping, delaying and reversal. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit.Length
open Module MeasureTheory Measure Filter Topology Set Metric NNReal Weak
open scoped ContDiff

open AbsolutelyContinuousOnInterval

variable {L : Type*} [MetricSpace L] {s r b : ℝ} {f : ℝ → L} {g : ℝ → ℝ}

theorem disjoint (h : Monotone g ∨ Antitone g) {x y u v : ℝ}
    (d : Disjoint (uIoc x y) (uIoc u v)) : Disjoint (uIoc (g x) (g y)) (uIoc (g u) (g v)) := by
  simp only [uIoc,Ioc_disjoint_Ioc] at d ⊢
  rcases h with m | m
  · simpa only [m.map_min,m.map_max] using m d
  · simpa only [m.map_min,m.map_max] using m d

theorem change_time (a : AbsolutelyContinuousOnInterval f 0 s)
    (h : Monotone g ∨ Antitone g) (d : ∀ x y, dist (g x) (g y) ≤ dist x y)
    (m : MapsTo g (uIcc 0 r) (uIcc 0 s)) :
    AbsolutelyContinuousOnInterval (fun t => f (g t)) 0 r := by
  rw [absolutelyContinuousOnInterval_iff] at a ⊢
  intro ε e
  obtain ⟨δ,p,q⟩ := a ε e
  refine ⟨δ,p,?_⟩
  rintro ⟨n,I⟩ ⟨k,z⟩ u
  let J (i : ℕ) := (g (I i).1,g (I i).2)
  exact q ⟨n,J⟩ ⟨fun i j => ⟨m (k i j).1,m (k i j).2⟩,
    fun _ i _ j v => disjoint h (z i j v)⟩
    ((Finset.sum_le_sum fun i _ => d (I i).1 (I i).2).trans_lt u)

end QINilpotent.PaperII.Audit.Length
