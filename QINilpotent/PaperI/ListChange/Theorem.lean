module

public import QINilpotent.PaperI.ListChange.Polynomial

/-! Paper I le:listchange for intertwining homomorphisms of weighted
lists. The cocycle lives on the larger list and may itself be pulled
back along any physical marking. -/
@[expose] public section
namespace QINilpotent.PaperI.Transfer
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Measure PaperII
open scoped CompactlySupported

open Estimates

variable {G H L M : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [Group H] [MetricSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup M] [NormedSpace ℝ M]
    {e : ExpChart G L} {d : ExpChart H M} {p : H →* G} (hp : Continuous p)
    (law : smoothLaw e) (law' : smoothLaw d)
    {φ : Kernel d} {ψ : Kernel e} {K : Set L} {y : G}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [MeasurableSpace G] [MeasurableSpace H] 
    {ν : Measure G} {η : Measure H} 
    {W : G → Kernel d →ₗ[ℝ] Hilbert μ} {V : Kernel e →ₗ[ℝ] Hilbert μ}
    {σ : DyadicLaw G} {S : Action G (Hilbert μ)}
    {u u' : Family d μ} {v v' : Family e μ}
variable [BorelSpace H] [IsHaarMeasure η] [BorelSpace G] [IsHaarMeasure ν]
    [IsInvInvariant ν] [FiniteDimensional ℝ L] [FiniteDimensional ℝ M]
    [MeasurableSpace L] [BorelSpace L] [MeasurableSpace M] [IsProbabilityMeasure μ]
    {C ρ : ℝ} (hS : S.Strong) (P : Spatial S)
    (hσ : Shrinks σ e C ρ) (hν : IsAddHaarMeasure (ν.map e.exp.symm))
variable [IsMulRightInvariant ν] [IsMulRightInvariant η]
    {τ : DyadicLaw H} {f : G → Hilbert μ} (hf : Continuous f)
    (commute : ∀ (n : ℕ) h, p (τ.act n h) = σ.act n (p h))
    (add : ∀ g h, f (g*h) = f g + S.T g (f h))
    (poly : ℕ → List (Term M))
open Areas (sample paired sample_cont)
noncomputable def sampled (e : ExpChart G L) (ν : Measure G) [IsHaarMeasure ν]
    (σ : DyadicLaw G) (f : G → Hilbert μ) (hf : Continuous f) : Family e μ :=
  paired ν (sample σ f) (sample_cont σ hf)
include commute add in
omit [IsInvInvariant ν] [MeasurableSpace L] [BorelSpace L] [MeasurableSpace M]
    [IsProbabilityMeasure μ] in
theorem aligned_samples :
    Aligned hp law η ν σ S
      (differential law' id poly (sampled d η τ (f ∘ p) (hf.comp hp)))
      (differential law (d.logHom e p hp) poly (sampled e ν σ f hf)) := by
  apply Aligned.polynomial law' hp law (sample_cont σ hf) (sample_cont τ (hf.comp hp)) _ poly
  intro n y z
  simp only [sample,Function.comp_apply,map_mul,commute,add]
include hS P hσ hν commute add
theorem listchange_zero
    (h : Tested (Square μ) (η.map d.exp.symm) 0
      (differential law' id poly (sampled d η τ (f ∘ p) (hf.comp hp)))) :
    Tested (Square μ) (ν.map e.exp.symm) 0
      (differential law (d.logHom e p hp) poly (sampled e ν σ f hf)) :=
  (aligned_samples hp law law' hf commute add poly).tested hS P hσ hν h
variable {V₀ : Type*} [NormedAddCommGroup V₀] [NormedSpace ℝ V₀]
    {i : V₀ →ₗ[ℝ] M} {δ : Dilations H} {c : ℕ}
    [BorelSpace M] (H₀ : Stratified d δ i c) (hη : IsAddHaarMeasure (η.map d.exp.symm))
include hη H₀ in
theorem listchange
    (h : High (Square μ) (η.map d.exp.symm)
      (differential law' id poly (sampled d η τ (f ∘ p) (hf.comp hp)))) :
    ∃ b₀, ∀ b ≥ b₀, ∀ x : M, Tested (Square μ) (ν.map e.exp.symm) 0
      ((D law (d.logHom e p hp x) ^ b)
        (differential law (d.logHom e p hp) poly (sampled e ν σ f hf))) :=
  (aligned_samples hp law law' hf commute add poly).high hS P hσ hν H₀ hη h

end QINilpotent.PaperI.Transfer
