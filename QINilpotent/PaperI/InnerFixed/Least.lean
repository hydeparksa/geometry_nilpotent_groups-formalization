module

public import QINilpotent.PaperI.InnerFixed.First

/-! Gauge independence in the least-ideal lemma, valid for every attained ideal. -/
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
variable {x y : Ω → M} {α β : L →ₗ[ℝ] Values M (Hilbert μ)}
    {N J : Submodule ℝ M}
variable (h : F.Marked e S θ) (mom : ∀ a, PolyMoments μ (rep (θ a)))
    (hx : Gauge e h.acts.spatial x) (s : F.Twisted e x α) (hα : Concentrated N α)
    {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]

include D C h mom hx s hα
variable (hy : Gauge e h.acts.spatial y) (t : F.Twisted e y β) (hβ : Concentrated N β)
include hy t hβ

theorem Marked.independent :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (_ : I.toSubmodule = N) (V : Piece I (second I) U)
      (a : FirstMap e (avg α) I) (b : FirstMap e (avg β) I),
      FirstMap.inner (avg α) I = FirstMap.inner (avg β) I ∧
      (∀ j, chain (Scaling.residual S α V C a) j = chain (Scaling.residual S β V C b) j) ∧
      stable (Scaling.residual S α V C a) = stable (Scaling.residual S β V C b) := by
  intro _ _ I hi V a b
  subst N
  have hn : d.ideal I.toSubmodule := fun _ _ hz => I.lie_mem hz
  have ha := h.gauge_fixed D C mom hx s hα I rfl V a
  have hb := h.gauge_fixed D C mom hy t hβ I rfl V b
  have h₁ := t.chain_le D h.acts h.strong hn hy hβ hx s hα C h.stationary I rfl V b a ha
  have h₂ := s.chain_le D h.acts h.strong hn hx hα hy t hβ C h.stationary I rfl V a b hb
  have eq := fun j => le_antisymm (h₁ j) (h₂ j)
  exact ⟨s.inner_ideal D h.acts h.stationary hn hx hy t hα hβ I rfl,eq,
    congrArg (fun f : ℕ → Submodule ℝ U => ⨅ j, f j) (funext eq)⟩

end Cocycle

end QINilpotent.PaperI.Scaling
