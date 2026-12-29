module

public import QINilpotent.PaperI.InnerScaling.Attained

/-! The inner graded isomorphism and the kernel of the inner marking, eq:grinner. -/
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

theorem Velocity.grinner :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M), MC e S θ → Attains I θ →
    ∀ (b : FirstMap e (avg θ) I) {K : Subgroup H} (mK : d.matches K I.toSubmodule),
    let mJ : e.matches (b.D C) (FirstMap.inner (avg θ) I) := b.exp_mem C
    ∀ (P : Split (restrict C mJ)) (Q : Split (restrict D mK)),
      InnerComparison mJ mK C D P Q F θ := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  let _ : LieModule.IsNilpotent M M := nilpotence D
  intro _ _ I h hn b K mK mJ P Q
  have hi : d.ideal I.toSubmodule := fun _ _ hy => I.lie_mem hy
  refine v.inner_comparison mJ mK C D P Q r strong hb hi
    (inner_velocity hn) (fun _ hx => hx) ?_ ?_ (b.dimensions dims)
  · intro y hy
    rw [derived_eq D]
    exact inner_surjective b y hy
  · intro a l hl
    rw [derived_eq D] at hl
    exact inner_centred hn hS h hB C b a l hl

end Cocycle

end QINilpotent.PaperI.Scaling
