module

public import QINilpotent.PaperI.StationaryVelocity.Comparison
public import QINilpotent.PaperI.SmoothCycle.Conclusion

/-! Marked rigidity for a stationary family, including the full choice of the limit extension. -/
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
variable [IsTopologicalGroup H] {m : ℕ} (D : CentralFiltration d m)
variable [IsProbabilityMeasure μ]
variable [IsTopologicalGroup G] [FiniteDimensional ℝ L] {c : ℕ} (C : CentralFiltration e c)
namespace Cocycle
variable {F : Cocycle μ G d}
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (O : Ordinary d V W) {P : ℕ → Space S} (hP : Common e P)
    (hp : Function.Surjective O.p)
    (ker : ∀ y, O.p y = 0 → y ∈ series D 1)

def Rigidity (C : CentralFiltration e c) (O : Ordinary d V W)
    (P : ℕ → Space S) (θ : L →ₗ[ℝ] Values M (Hilbert μ)) : Prop :=
  let _ := ExpChart.lieRing O.smooth
  let _ := ExpChart.lieAlgebra O.smooth
  let _ := ExpChart.lieRing C.smooth
  let _ := ExpChart.lieAlgebra C.smooth
  let J := initial e S d θ
  (∃! z : ℕ → Values V (Hilbert μ), ∀ j, Plain e (P j) (J.original O) (z j)) ∧
  ∀ z : ℕ → Values V (Hilbert μ), (∀ j, Plain e (P j) (J.original O) (z j)) →
  ∀ (T : Submodule ℝ (ℕ → ℝ)) (L₀ : T →ₗ[ℝ] ℝ), converging ≤ T →
  (∀ (u : T) (a : ℝ), Tendsto (u : ℕ → ℝ) atTop (𝓝 a) → L₀ u = a) →
  ∀ dom : ∀ a (f : W →ₗ[ℝ] ℝ), (fun j => f (J.qseq O z j a)) ∈ T,
    ∃ B : L ≃ₗ⁅ℝ⁆ M, (∀ a, O.p (B a) = O.p (mean μ (θ a))) ∧
      ∀ a (f : W →ₗ[ℝ] ℝ), f (O.q (B a)) = L₀ ⟨_,dom a f⟩

include hP hp

theorem Marked.step_two (h : F.Marked e S θ) (D : CentralFiltration d 2)
    (ker : ∀ y, O.p y = 0 → y ∈ series D 1) : Rigidity C O P θ :=
  Mark.class_two θ O h.stationary D C.smooth hP h.strong h.dims (h.onto_first _ hp O.kill)
    ker (h.mc D C)

end Cocycle

end QINilpotent.PaperI.Scaling
