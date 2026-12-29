module

public import QINilpotent.PaperI.VelocityRestriction.Restricted

/-! The velocity and the local moment estimates descend in actual subgroup coordinates. -/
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
    (mJ : e.matches J U) (mK : d.matches K N) (law : smoothLaw d)
    (h : ∀ g : J, ∀ᵐ ω ∂μ, F.b g.val ω ∈ N)
variable [FiniteDimensional ℝ L] (smooth : smoothLaw e)

noncomputable def narrowField (N : Submodule ℝ M) (U : Submodule ℝ L)
    (θ : L →ₗ[ℝ] Values M (Hilbert μ)) :=
  (push (back N)).comp (θ.comp U.subtype)

omit [FiniteDimensional ℝ L] in
theorem narrow_mean (θ : L →ₗ[ℝ] Values M (Hilbert μ)) (x : U) :
    mean μ (narrowField N U θ x) = back N (mean μ (θ x.val)) :=
  mean_push _ _

omit [IsTopologicalGroup H] [FiniteDimensional ℝ L] [IsProbabilityMeasure μ] in
theorem narrow_bounded (b : F.LocallyBounded) : (narrow mK law h).LocallyBounded := by
  intro g p hp ht
  obtain ⟨B,hB⟩ := F.local_image b (back N).toContinuousLinearMap g.val hp ht
  exact ⟨B,(continuous_subtypeVal.tendsto g).eventually hB⟩

omit [IsTopologicalGroup H] in
include v in
theorem Velocity.narrow :
    (Cocycle.narrow mK law h).Velocity (mJ.restrict smooth) (narrowField N U θ) := by
  intro a
  exact ((v a.val).linear (back N)).congr (fun _ => ae_eq_refl _)
    (Eventually.of_forall fun _ => map_zero _) (rep_push (back N) (θ a.val)).symm

end Cocycle

end QINilpotent.PaperI.Scaling
