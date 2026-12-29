module

public import QINilpotent.PaperI.ScaleLimit.Scaled

/-! Converging deterministic logarithms multiply according to the graded product. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Filter Topology MeasureTheory
open scoped ENNReal Pointwise

variable {Ω G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] {d : ExpChart H M}

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [TopologicalSpace G] [IsTopologicalGroup G] {e : ExpChart G L}
    {m : ℕ} {D : CentralFiltration d m}
    [FiniteDimensional ℝ M] [IsProbabilityMeasure μ]

namespace Cocycle
variable (F : Cocycle μ G d) {c : ℕ} {C : CentralFiltration e c}
    (P : Split C) (Q : Split D)
variable [FiniteDimensional ℝ L]
variable {I : Type*} {l : Filter I} {t : I → ℝ} {a b : M} {x y : I → L}

theorem scale_mul (ht : Tendsto t l (𝓝 0)) (ne : ∀ᶠ i in l, t i ≠ 0)
    (u : MomentLimit μ l (fun i => F.scaled P Q (t i) (x i)) a)
    (v : MomentLimit μ l (fun i => F.scaled P Q (t i) (y i)) b) :
    MomentLimit μ l (fun i => F.scaled P Q (t i) (P.prod (t i) (x i) (y i))) (Q.prod 0 a b) := by
  have v' := v.shift (σ := fun i => F.shift (arg P (t i) (x i))) (fun _ => F.mp _)
  have z := (MomentLimit.deterministic ht).pair (u.pair v')
  apply (z.poly Q.polynomial).congr
  exact ne.mono fun i hi => (F.scaled_prod P Q hi (x i) (y i)).symm

end Cocycle

end QINilpotent.PaperI.Scaling
