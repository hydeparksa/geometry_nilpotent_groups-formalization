module

public import QINilpotent.PaperI.HeatSymmetry.Symmetrise

/-! Paper I §3, le:heat for positive Rockland operators in arbitrary word presentations. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Module Set
open MeasureTheory Measure PaperII PaperII.Weak Filter Topology Metric
open scoped SchwartzMap ContDiff
open FreeAlgebra (lift lift_ι_apply)
open Operator Heat

namespace Heat
open Operator Scaling
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [FiniteDimensional ℝ L] [IsTopologicalGroup G] {c : ℕ}
    (A : GradedScale e)
    [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsAddHaarMeasure ν]
    {q : ℝ} (hq : 1 < q) {d : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ι κ : Type*} {W : Raw L Ω} {z : Ω → ℝ}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {u : Family e μ}
    (H : Stratified e δ i c) (v : Basis ι ℝ V)
    {a : ι → ℕ} (ha : ∀ j, 0 < a j) (hv : ∀ j r, A.act r (i (v j)) = r^a j • i (v j))
    {α : ℝ}

universe w
variable {Y : κ → L} {P : Operator κ}

theorem symmetrised_rockland (hd : 0 < d)
    (hom : HomogeneousS A d (onS H.central Y P))
    (p : Operator.Positive ν H.central.smooth Y P)
    (k : Rockland.{w} Y H.central.smooth P) :
    PositiveRockland.{w} A ν H.central Y (symmetrise P) d where
  degree := hd
  invariant := invariant _ _ _
  homogeneous := by rw [p.symmetrise_schwartz H]; exact hom
  self := symmetrise_self _
  positive := by
    unfold Operator.Positive
    rw [p.symmetrise_test H]
    exact p
  injective := p.symmetrise_rockland H k

include ha hv

/-- Paper I, le:heat. A real left-invariant positive homogeneous Rockland
operator may be given by any word expression in invariant fields. -/
theorem inversion_positive (FR : FischerRuzhansky.{w} A ν H.central Y)
    (hd : 0 < d) (hom : HomogeneousS A d (onS H.central Y P))
    (p : Operator.Positive ν H.central.smooth Y P) (k : Rockland.{w} Y H.central.smooth P)
    (hα : 0 < α) {w : Ω → 𝓢(L, ℝ) →L[ℝ] ℝ} {m : ℕ}
    (random : ∀ φ, AEMeasurable (fun o => w o φ) μ)
    (order : ∀ᵐ o ∂μ, OrderAt m (w o))
    (res : ∃ b, Uniform.Outside μ true ν b (fun (φ : Kernel e) n o =>
      applied H.central (fun _ => Y) (adj P) (scaled A hq α w) n o (asSchwartz φ))) :
    ∃ b, Uniform.Outside μ true ν b (fun (φ : Kernel e) n o =>
      scaled A hq α w n o (asSchwartz φ)) := by
  apply inversion_random A ν hq H v ha hv FR
    (symmetrised_rockland A ν H hd hom p k) hα random order
  simp only [applied,ContinuousLinearMap.comp_apply,onS_test,symmetrise_self,
    p.symmetrise_test H,p.self H] at res ⊢
  exact res

end Heat

end QINilpotent.PaperI.Estimates
