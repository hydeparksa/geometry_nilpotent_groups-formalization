module

public import QINilpotent.PaperI.StationaryVelocity.Metric

/-! The averaged first marking is onto in any ordinary coordinates. -/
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
variable (h : F.Marked e S θ)

include h

omit [FiniteDimensional ℝ L] [IsTopologicalGroup G] in
theorem Marked.onto_first {V : Type*} [AddCommGroup V] [Module ℝ V]
    (p : M →ₗ[ℝ] V) (hp : Function.Surjective p) (kill : ∀ x y, p (d.ad x y) = 0) :
    Function.Surjective (fun a => p (mean μ (θ a))) := by
  have hh : derived d ⊤ ≤ LinearMap.ker p := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,_,y,_,rfl⟩
    exact kill _ _
  intro v
  obtain ⟨y,rfl⟩ := hp v
  obtain ⟨x,hx⟩ := h.onto y
  have e := LinearMap.mem_ker.mp (hh hx)
  rw [map_sub,sub_eq_zero] at e
  exact ⟨x,e.symm⟩

include C in
theorem Marked.firstMap :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ I : LieIdeal ℝ M, Attains I θ → FirstMap e (avg θ) I := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I hn
  refine ⟨(h.mc D C).in_second h.stationary C.smooth hn,?_⟩
  have he := h.onto
  rw [derived_top D] at he
  exact he

end Cocycle

end QINilpotent.PaperI.Scaling
