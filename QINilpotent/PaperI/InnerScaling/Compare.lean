module

public import QINilpotent.PaperI.InnerScaling.Means

/-! Scaling on a normal subgroup with conditionally centred first fluctuations. -/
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
variable (r : F.Acts S) (strong : S.Strong) (hb : F.LocallyBounded) [J.Normal]

def InnerComparison (F : Cocycle μ G d) (θ : L →ₗ[ℝ] Values M (Hilbert μ)) :=
  ∃ h : ∀ g : J, ∀ᵐ ω ∂μ, F.b g.val ω ∈ N, ∃ Φ,
    (narrow mK D.smooth h).GradedLimit P Q (marking Q (narrowField N U θ)) Φ ∧
    Function.Bijective Φ ∧ ∀ x : U, mean μ (θ x.val) ∈ derived d N ↔ x.val ∈ derived e U

include v r strong hb

theorem Velocity.inner_comparison (hN : d.ideal N)
    (hi : ∀ x ∈ U, ∀ᵐ ω ∂μ, rep (θ x) ω ∈ N)
    (ha : ∀ x ∈ U, mean μ (θ x) ∈ N)
    (hs : ∀ y ∈ N, ∃ a : U, y - mean μ (θ a.val) ∈ derived d N)
    (hc : ∀ a : U, ∀ l : Dual ℝ M, (∀ x ∈ derived d N, l x = 0) →
      fluct (θ a.val) l ∈ (Space.fixed S J).Wᗮ)
    (dim : finrank ℝ U = finrank ℝ N) :
    InnerComparison mJ mK C D P Q F θ := by
  have hh := v.subgroup_mem D hN mJ hi
  have sp := narrow_acts mK D.smooth hh r
  have ss := strong_subgroup J strong
  have step := (v.narrow mJ mK D.smooth hh C.smooth).first Q sp ss P
    (narrow_centred mK D Q hc)
  obtain ⟨Φ,s⟩ := step.conclusion ss (narrow_bounded mK D.smooth hh hb)
  have bij := s.iso dim (narrow_onto mK D Q hs)
  refine ⟨hh,Φ,s,bij,fun x => ?_⟩
  rw [← restrict_second C mJ,← s.ker bij.1,narrow_first,innerFirst_mem D mK Q (ha _ x.property)]

end Cocycle

end QINilpotent.PaperI.Scaling
