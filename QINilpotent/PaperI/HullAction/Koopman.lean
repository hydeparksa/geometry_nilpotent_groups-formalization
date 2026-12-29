module

public import QINilpotent.PaperI.HullAction.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-! The Koopman action on the hull is orthogonal and strongly continuous. Ergodicity makes the constants exactly its fixed vectors. -/
@[expose] public section
namespace QINilpotent.PaperI.Hull
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Metric

variable {G Ω : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace Ω]
    [MeasurableSpace Ω] {T : Motion G Ω} {μ : Measure Ω}

namespace Motion
variable (h : T.Invariant μ)

noncomputable def Invariant.koopman : Action G (Hilbert μ) where
  T := {
    toFun g := (Lp.compMeasurePreservingₗᵢ ℝ (T.act g) (h g)).toContinuousLinearMap
    map_one' := by
      apply ContinuousLinearMap.ext
      intro u
      change Lp.compMeasurePreserving (T.act 1) (h 1) u = u
      apply Lp.ext
      exact (Lp.coeFn_compMeasurePreserving u (h 1)).trans
        (show u ∘ T.act 1 =ᵐ[μ] u by simp only [Function.comp_def,T.one]; exact ae_eq_refl _)
    map_mul' g k := by
      apply ContinuousLinearMap.ext
      intro u
      change Lp.compMeasurePreserving (T.act (g*k)) (h _) u =
        Lp.compMeasurePreserving (T.act g) (h _) (Lp.compMeasurePreserving (T.act k) (h _) u)
      rw [← Lp.compMeasurePreserving_comp_apply]
      have he : T.act (g*k) = T.act k ∘ T.act g := funext (T.mul g k)
      congr 2
  }
  iso g u v := (Lp.compMeasurePreservingₗᵢ ℝ (T.act g) (h g)).inner_map_map u v

theorem Invariant.apply (g : G) (u : Hilbert μ) :
    ⇑(h.koopman.T g u) =ᵐ[μ] u ∘ T.act g :=
  Lp.coeFn_compMeasurePreserving _ _

theorem Invariant.stationary [IsFiniteMeasure μ] (erg : T.Ergodic μ) :
    Stationary h.koopman where
  fixed g := by
    apply Lp.ext
    apply (h.apply g _).trans
    have hc := Lp.coeFn_const 2 μ (1:ℝ)
    exact ((h g).quasiMeasurePreserving.ae_eq_comp hc).trans hc.symm
  ergodic x hx := erg x fun g => by
    have eq := h.apply g x
    rwa [(Space.mem_fixed _ _).mp hx _ (Subgroup.mem_top g)] at eq

theorem Invariant.strong [BorelSpace Ω] [CompactSpace Ω] [T2Space Ω]
    [SecondCountableTopology Ω] [IsFiniteMeasure μ] : h.koopman.Strong := by
  let ψ : G → C(Ω,Ω) := fun g => ⟨T.act g,T.shift _⟩
  have hc : Continuous ψ := ContinuousMap.continuous_of_continuous_uncurry ψ T.cont
  intro u
  exact (continuous_const (y := u)).compMeasurePreservingLp hc (fun g => h g) (by simp)

end Motion

end QINilpotent.PaperI.Hull
