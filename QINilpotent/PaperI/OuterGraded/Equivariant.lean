module

public import QINilpotent.PaperI.OuterGraded.First

/-! The scaling limit itself identifies both graded ideals with their outer actions. -/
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
variable {N : Submodule ℝ M} {U : Submodule ℝ L} {J : Subgroup G} {K : Subgroup H}
    (mJ : e.matches J U) (mK : d.matches K N)
    (h : ∀ g : J, ∀ᵐ ω ∂μ, F.b g.val ω ∈ N)

variable [IsTopologicalGroup G] [FiniteDimensional ℝ L] {c : ℕ}
    (C : CentralFiltration e c) (D : CentralFiltration d m)
    (P : Split (restrict C mJ)) (Q : Split (restrict D mK))
variable (hu : e.ideal U) (hn : d.ideal N)

def Equivariant (F : Cocycle μ G d) (θ : L →ₗ[ℝ] Values M (Hilbert μ)) :=
  ∃ h : ∀ g : J, ∀ᵐ ω ∂μ, F.b g.val ω ∈ N, ∃ Φ,
    (narrow mK D.smooth h).GradedLimit P Q (marking Q (narrowField N U θ)) Φ ∧
    Function.Bijective Φ ∧
    (∀ x : U, mean μ (θ x.val) ∈ derived d N ↔ x.val ∈ derived e U) ∧
    ∀ x y, Φ (outer C mJ hu P x y) = outer D mK hn Q (mean μ (θ x)) (Φ y)

theorem InnerComparison.equivariant (s : InnerComparison mJ mK C D P Q F θ)
    (hA : ∀ x ∈ U, mean μ (θ x) ∈ N)
    (hc : ∀ x y, mean μ (θ (e.ad x y)) - d.ad (mean μ (θ x)) (mean μ (θ y)) ∈ derived d N) :
    Equivariant mJ mK C D P Q hu hn F θ := by
  obtain ⟨h,Φ,t,bij,k⟩ := s
  refine ⟨h,Φ,t,bij,k,outer_intertwine mJ mK C D P Q hu hn ((mean μ).comp θ)
    hA hc t.bracket ?_⟩
  intro x
  rw [← t.blocks,t.first,narrow_first]
  rfl

end Cocycle

end QINilpotent.PaperI.Scaling
