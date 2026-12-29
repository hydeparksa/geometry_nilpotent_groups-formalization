module

public import QINilpotent.PaperI.MarkSmall.Base

/-! Marked rigidity for a target of class at most two, starting with the original velocity. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {H N V Z : Type*} [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    {l : ExpChart N H} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ Z]
    [IsProbabilityMeasure μ]
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {S : Action G (Hilbert μ)}
variable (θ : L →ₗ[ℝ] Values H (Hilbert μ))
variable (O : Ordinary l V Z) (hS : Stationary S) (C : CentralFiltration l 2)
    [FiniteDimensional ℝ L] (law : smoothLaw e) {P : ℕ → Space S} (hP : Common e P)
    (strong : S.Strong) (dims : finrank ℝ L = finrank ℝ H)
    (onto : Function.Surjective (fun a => O.p (mean μ (θ a))))

include hS hP C strong dims onto in
theorem class_two :
    let _ := ExpChart.lieRing O.smooth
    let _ := ExpChart.lieAlgebra O.smooth
    let _ := ExpChart.lieRing law
    let _ := ExpChart.lieAlgebra law
    let D := initial e S l θ
    (∀ y : H, O.p y = 0 → y ∈ layer H 1) →
    MC e S θ →
      (∃! z : ℕ → Values V (Hilbert μ), ∀ j, Plain e (P j) (D.original O) (z j)) ∧
      ∀ z : ℕ → Values V (Hilbert μ), (∀ j, Plain e (P j) (D.original O) (z j)) →
      ∀ (M : Submodule ℝ (ℕ → ℝ)) (F : M →ₗ[ℝ] ℝ), converging ≤ M →
      (∀ (u : M) (a : ℝ), Tendsto (u : ℕ → ℝ) atTop (𝓝 a) → F u = a) →
      ∀ dom : ∀ a (f : Z →ₗ[ℝ] ℝ), (fun j => f (D.qseq O z j a)) ∈ M,
        ∃ B : L ≃ₗ⁅ℝ⁆ H, (∀ a, O.p (B a) = O.p (mean μ (θ a))) ∧
          ∀ a (f : Z →ₗ[ℝ] ℝ), f (O.q (B a)) = F ⟨_,dom a f⟩ := by
  let _ := ExpChart.lieRing O.smooth
  let _ := ExpChart.lieAlgebra O.smooth
  intro _ _ _ _ D ker h
  refine ⟨D.original_primitive O hS C law hP h,fun z hz M F hm hf dom => ?_⟩
  have hc : O.p (mean μ D.b) = 0 := by
    change O.p (mean μ (0 : Values H (Hilbert μ))) = 0
    rw [map_zero,map_zero]
  exact D.marked_small O hS C law hP strong dims onto hc hz M F hm hf dom ker h ⊤
    (fun _ => Eventually.of_forall fun _ => LieSubmodule.mem_top _) (third_top C)

end QINilpotent.PaperI.Mark
