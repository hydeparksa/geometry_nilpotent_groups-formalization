module

public import QINilpotent.PaperI.AreaAffine.Stationary
public import QINilpotent.PaperI.AreaProducts.Linear

/-! The affine decomposition with simultaneous control of every coefficient and the remainder. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

open Estimates Transfer PaperII.Weak Measure
open PaperII
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ}
    {ι : Type*} [Fintype ι] (H : Stratified e δ i c) (v : Basis ι ℝ V)
    {w : Family e μ} {φ : Kernel e}
variable {σ : DyadicLaw G} {S : Action G (Hilbert μ)} {f : G → Hilbert μ}
    {s u : ℝ} {a b : ℕ → Hilbert μ} {B : Set G}

variable {A : ι → ℕ → Hilbert μ} {F : ℕ → G → Hilbert μ}

structure Approximation (H : Stratified e δ i c) (v : Basis ι ℝ V)
    (σ : DyadicLaw G) (S : Action G (Hilbert μ))
    (F : ℕ → G → Hilbert μ) (A : ι → ℕ → Hilbert μ) : Prop where
  regular : ∀ n, Regular (F n)
  maximal : ∀ j, Maximal (A j)
  error : CompactError σ S (remainder H v F A)

theorem Approximation.linear [IsProbabilityMeasure μ] (h : Approximation H v σ S F A) (n : ℕ) :
    Regular (linearPart H v A n) :=
  Regular.sum Finset.univ fun j _ =>
    (Regular.fixed ((h.maximal j).poly n).all).smul (coord_continuous H v j)

theorem Approximation.residual [IsProbabilityMeasure μ] (h : Approximation H v σ S F A) (n : ℕ) :
    Regular (remainder H v F A n) :=
  (h.regular n).sub (h.linear H v n)

variable [MeasurableSpace L] [BorelSpace L] {ρ : Measure L} [IsAddHaarMeasure ρ]
variable [MeasurableSpace G] [BorelSpace G] {ν : Measure G} [IsHaarMeasure ν]
    [IsAddHaarMeasure (ν.map e.exp.symm)]
variable [IsInvInvariant ν] [IsProbabilityMeasure μ] {hs : S.Strong}
    {C q : ℝ} (P : Spatial S) (h : Shrinks σ e C q)

include P h in
theorem affine_approximation (hp : 0 < s) (hf : Continuous f) (ha : Scaling.Additive S f)
    (hB : BoxCost u (sample σ f))
    (hd : ∀ j, Alternative ν σ hs (stratifiedLaw H) (i (v j))
      (paired ν (normalised σ s f) (normalised_cont σ s hf))) :
    ∃ A : ι → ℕ → Hilbert μ, Approximation H v σ S (normalised σ s f) A ∧
      ∀ j, SplitDerivative ν σ hs (stratifiedLaw H) (i (v j))
        (paired ν (normalised σ s f) (normalised_cont σ s hf)) → Squares (A j) := by
  let w : Family e μ := paired ν (normalised σ s f) (normalised_cont σ s hf)
  have hc : FirstControl H v (ν.map e.exp.symm) w := fun j => (hd j).tested P h
  obtain ⟨ψ,hψ⟩ := centred_exists e (ν.map e.exp.symm)
  refine ⟨coefficient H v w ψ, ⟨fun n => ?_,fun j => (hd j).maximal P h ψ,
    hc.error H v hp hf ha hψ hB⟩,fun j hj => tested_at (hj.tested P h) (.trivial _ ψ)⟩
  have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  exact (hB.regular (sample_cont σ hf) n).smul (continuous_const (y := ((2^n:ℝ)^s)⁻¹))

end QINilpotent.PaperI.Areas
