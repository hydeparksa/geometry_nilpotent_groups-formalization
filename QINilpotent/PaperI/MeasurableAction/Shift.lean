module

public import QINilpotent.PaperI.MeasurableAction.Continuity

/-! A jointly measurable probability-preserving right action, with ergodicity expressed on L². -/
@[expose] public section
namespace QINilpotent.PaperI.Hull
open Module Set
open Filter Topology MeasureTheory Metric
open Cuts Mark
open scoped Pointwise ENNReal RealInnerProductSpace

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {G : Type*} [Group G] [TopologicalSpace G]

structure Shift (μ : Measure Ω) [IsProbabilityMeasure μ] (G : Type*) [Group G]
    [TopologicalSpace G] where
  act : G → Ω → Ω
  one : ∀ ω, act 1 ω = ω
  mul : ∀ g h ω, act (g*h) ω = act h (act g ω)
  mp : ∀ g, MeasurePreserving (act g) μ μ
  joint : let _ := borel G
         Measurable (Function.uncurry act)
  ergodic : ∀ u : Hilbert μ, (∀ g, ⇑u =ᵐ[μ] u ∘ act g) → ∃ t : ℝ, u = t • ones μ

namespace Shift
variable (T : Shift μ G)

noncomputable def koopman : Action G (Hilbert μ) where
  T := {
    toFun g := (Lp.compMeasurePreservingₗᵢ ℝ (T.act g) (T.mp g)).toContinuousLinearMap
    map_one' := by
      apply ContinuousLinearMap.ext
      intro u
      change Lp.compMeasurePreserving (T.act 1) (T.mp 1) u = u
      apply Lp.ext
      exact (Lp.coeFn_compMeasurePreserving u (T.mp 1)).trans
        (show u ∘ T.act 1 =ᵐ[μ] u by simp only [Function.comp_def,T.one]; exact ae_eq_refl _)
    map_mul' g k := by
      apply ContinuousLinearMap.ext
      intro u
      change Lp.compMeasurePreserving (T.act (g*k)) (T.mp _) u =
        Lp.compMeasurePreserving (T.act g) (T.mp _) (Lp.compMeasurePreserving (T.act k) (T.mp _) u)
      rw [← Lp.compMeasurePreserving_comp_apply]
      have he : T.act (g*k) = T.act k ∘ T.act g := funext (T.mul g k)
      congr 2
  }
  iso g u v := (Lp.compMeasurePreservingₗᵢ ℝ (T.act g) (T.mp g)).inner_map_map u v

theorem apply (g : G) (u : Hilbert μ) :
    ⇑(T.koopman.T g u) =ᵐ[μ] u ∘ T.act g :=
  Lp.coeFn_compMeasurePreserving _ _

theorem stationary :
    Stationary T.koopman where
  fixed g := by
    apply Lp.ext
    apply (T.apply g _).trans
    have hc := Lp.coeFn_const 2 μ (1:ℝ)
    exact ((T.mp g).quasiMeasurePreserving.ae_eq_comp hc).trans hc.symm
  ergodic x hx := T.ergodic x fun g => by
    have eq := T.apply g x
    rwa [(Space.mem_fixed _ _).mp hx _ (Subgroup.mem_top g)] at eq


theorem strong [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] : T.koopman.Strong := by
  let _ := borel G
  have : BorelSpace G := ⟨rfl⟩
  intro u
  exact measurable_continuous T.koopman u (measurable_orbits T.act T.mp T.joint T.apply u)

end Shift

end QINilpotent.PaperI.Hull
