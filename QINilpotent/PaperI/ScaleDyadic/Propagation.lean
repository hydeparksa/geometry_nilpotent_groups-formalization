module

public import QINilpotent.PaperI.ScaleDyadic.Gain

/-! On rays, convergence in the first layer forces the same deterministic limit in logarithmic coordinates. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Filter Topology MeasureTheory
open scoped ENNReal Pointwise

variable {Ω G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] {d : ExpChart H M}

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [TopologicalSpace G]
    {m : ℕ} {D : CentralFiltration d m}
    [FiniteDimensional ℝ M] [IsProbabilityMeasure μ]

namespace Cocycle
variable (F : Cocycle μ G d) (Q : Split D)
variable (e : ExpChart G L)
variable {x : L} {a : M} {i : ℕ}

omit [IsProbabilityMeasure μ] [FiniteDimensional ℝ M] in
theorem low_one (n : ℕ) (x : L) : F.low Q e 1 n x = F.piece Q e 0 n x := by
  funext ω
  rw [low,← Q.sum_lt,Finset.sum_range_one]
  rfl

omit [IsProbabilityMeasure μ] [FiniteDimensional ℝ M] in
theorem low_succ (i n : ℕ) (x : L) (ω : Ω) :
    F.low Q e (i+1) n x ω = F.low Q e i n x ω + F.piece Q e i n x ω := by
  rw [low,low,← Q.sum_lt,← Q.sum_lt,Finset.sum_range_succ]
  rfl

theorem propagate (hF : F.LocallyBounded)
    (h : MomentLimit μ (atTop ×ˢ 𝓝 x) (fun z : ℕ × L => F.piece Q e 0 z.1 z.2) a) :
    MomentLimit μ (atTop ×ˢ 𝓝 x) (fun z : ℕ × L => F.ray Q e z.1 z.2) a := by
  have hh (k : ℕ) : MomentLimit μ (atTop ×ˢ 𝓝 x)
      (fun z : ℕ × L => F.low Q e (k+1) z.1 z.2) a := by
    induction k with
    | zero => simp only [zero_add,low_one]; exact h
    | succ k ih =>
      have ha := ih.add (F.piece_gain Q e hF (Nat.succ_pos k) ih)
      rw [add_zero] at ha
      apply ha.congr
      exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => (F.low_succ Q e _ _ _ _).symm
  apply (hh m).congr
  refine Eventually.of_forall fun z => Eventually.of_forall fun ω => ?_
  change F.ray Q e z.1 z.2 ω - Q.tail (m+1) (F.ray Q e z.1 z.2 ω) = _
  rw [Q.stopped (Nat.le_succ m),sub_zero]

end Cocycle

end QINilpotent.PaperI.Scaling
