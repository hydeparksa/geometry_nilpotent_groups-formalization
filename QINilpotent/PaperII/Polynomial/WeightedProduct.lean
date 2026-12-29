module

public import QINilpotent.PaperII.Polynomial.Scale

/-! Multiplication by a smooth homogeneous coefficient increases
the ordinary derivative order by at most its weight. -/
@[expose] public section
namespace QINilpotent.PaperII.Weak
open Module MeasureTheory Measure Filter Topology Set Metric
open scoped ContDiff

open FiniteType

variable {G L V : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {Ω : Set G} {F : Functional e Ω} {n a b k : ℕ}

theorem weakOrd_add (v w : L) (F : Functional e Ω) :
    weakOrd e Ω (v+w) F = weakOrd e Ω v F + weakOrd e Ω w F := by
  apply LinearMap.ext
  intro φ
  have eq : ordinary (v+w) φ = ordinary v φ + ordinary w φ := by
    apply value_ext
    intro x
    change value _ x = value _ x + value _ x
    rw [ordinary_value,ordinary_value,ordinary_value,map_add]
  rw [LinearMap.add_apply,weakOrd_apply,weakOrd_apply,weakOrd_apply,eq,map_add,neg_add]

theorem times_zero {p : L → ℝ} (hp : ContDiff ℝ ∞ p) (h : ∀ x, p x = 0)
    (F : Functional e Ω) : times hp F = 0 := by
  apply LinearMap.ext
  intro φ
  have zero : timesTest hp φ = 0 := by
    apply value_ext
    intro x
    rw [timesTest_value,h,zero_mul]
    rfl
  rw [times_apply,zero,map_zero,LinearMap.zero_apply]

variable [IsTopologicalGroup G] (H : Stratified e D i c)

include H in
theorem killed_layers (h : ∀ j v, v ∈ stratum e i j →
    killed (weakOrd e Ω) n (weakOrd e Ω v F)) : killed (weakOrd e Ω) (n+1) F := by
  apply killed.of_step
  intro v
  induction v using H.layer_induction with
  | mem j v hv => exact h j v hv
  | zero => exact h 0 0 (Submodule.zero_mem _)
  | add v w a b => rw [weakOrd_add]; exact a.add b

include H in
theorem killed_times {p : L → ℝ} (hp : ContDiff ℝ ∞ p) (s : Scales e D a b p)
    (h : killed (weakOrd e Ω) k F) (le : k+a ≤ n+b) :
    killed (weakOrd e Ω) n (times hp F) := by
  induction n generalizing p b k F with
  | zero =>
    by_cases hz : a < b
    · rw [times_zero hp (s.zero hp.continuous hz)]
      exact killed.zero _ _
    have hk : k = 0 := by omega
    subst k
    rw [h.eq_zero,map_zero]
    exact killed.zero _ _
  | succ n ih =>
    cases k with
    | zero =>
      rw [h.eq_zero,map_zero]
      exact killed.zero _ _
    | succ k =>
      apply killed_layers H
      intro j v hv
      rw [weakOrd_times]
      have der := s.deriv hp (j := j) (v := v) (fun _ hr => H.weight hv hr)
      exact (ih _ der h (by omega)).add (ih _ s (h.step v) (by omega))

end QINilpotent.PaperII.Weak
