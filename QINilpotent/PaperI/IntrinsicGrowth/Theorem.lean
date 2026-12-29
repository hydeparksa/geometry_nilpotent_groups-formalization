module

public import QINilpotent.PaperI.IntrinsicGrowth.Layers
public import QINilpotent.PaperI.IntrinsicGrowth.Balls

/-! Raw moment bounds on all compact word balls, polynomial in the moment exponent. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise

variable {Ω A : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ}
    {C : CentralFiltration e c} (P : Split C)
    [FiniteDimensional ℝ L] [IsProbabilityMeasure μ]
    {F : Cocycle μ A e} {Z : Type*} [AddCommGroup Z] [Module ℝ Z]

include P in
theorem intrinsic_power (h : OnCompacts μ F.b) {j : ℕ} (q : L →ₗ[ℝ] Z)
    (kills : ∀ v ∈ series C j, q v = 0) (l : Dual ℝ Z) :
    WordPower (fun g p => lpNorm (fun ω => l (q (F.b g ω))) p μ) (j : ℝ) := by
  let O : Origins μ A := ⟨F.shift,F.mp⟩
  apply Alphabet.recover O (x := fun g ω => q (F.b g ω)) _ l
  intro B hB
  apply filtered_power P (Alphabet.halve O B) (x := fun w => F.b (Alphabet.point w))
    _ (Alphabet.short O hB h) _ q kills
  · intro w
    have law := F.rule (Alphabet.point ((Alphabet.halve O B).left w))
      (Alphabet.point ((Alphabet.halve O B).right w))
    rw [Alphabet.split] at law
    exact law
  · apply Alphabet.linear O hB (h.linear (P.pr 0))
    intro a b
    filter_upwards [F.rule a b] with ω hw
    rw [hw]
    have eq := P.first 1 (P.dil 1 (F.b a ω)) (P.dil 1 (F.b b (F.shift a ω)))
    rw [P.prod_scale one_ne_zero,P.dil_one,P.dil_one,P.dil_one] at eq
    exact eq

end QINilpotent.PaperI.Geometry
