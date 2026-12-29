module

public import QINilpotent.PaperI.OuterGraded.Equivariant

/-! Intertwining for every attained ideal in the stationary model. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω L : Type u} {G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)}
variable [IsTopologicalGroup H] {m : ℕ}
variable [IsProbabilityMeasure μ]
namespace Cocycle
variable {F : Cocycle μ G d} (v : F.Velocity e θ)
variable [IsTopologicalGroup G] [FiniteDimensional ℝ L] {c : ℕ}
    (C : CentralFiltration e c) (D : CentralFiltration d m)
    (r : F.Acts S) (strong : S.Strong) (hb : F.LocallyBounded)
    (hS : Stationary S) {B : ℕ → Space S} (hB : Common e B)
    (dims : finrank ℝ L = finrank ℝ M)

include v r strong hb hS hB dims

theorem Velocity.grinner_equivariant :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M), MC e S θ → Attains I θ →
    ∀ (b : FirstMap e (avg θ) I),
    let hi : d.ideal I.toSubmodule := fun _ _ hy => I.lie_mem hy
    let mK : d.matches (D.subgroup hi.closedUnder) I.toSubmodule := D.exp_mem hi.closedUnder
    let mJ : e.matches (b.D C) (FirstMap.inner (avg θ) I) := b.exp_mem C
    ∀ (P : Split (restrict C mJ)) (Q : Split (restrict D mK)),
      Equivariant mJ mK C D P Q b.ideal hi F θ := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I h hn b hi mK mJ P Q
  have t := v.grinner C D r strong hb hS hB dims I h hn b mK P Q
  apply t.equivariant mJ mK C D P Q b.ideal hi (fun _ hx => hx)
  intro x y
  rw [derived_eq D]
  exact b.curv x y

end Cocycle

end QINilpotent.PaperI.Scaling
