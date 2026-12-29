module

public import QINilpotent.PaperI.HeatHaar.Trivial

/-! Reduction to the Haar normalisation in the cited journal theorem. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Module Set
open MeasureTheory Measure PaperII PaperII.Weak Filter Topology
open scoped NNReal ContDiff SchwartzMap
open Operator

namespace Heat
universe w

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [FiniteDimensional ℝ L] {ι : Type*} {X : ι → L} {P Q : Operator ι}
    [MeasurableSpace L] {μ ν : Measure L} [IsTopologicalGroup G] {c d : ℕ}
    {A : GradedScale e} {C : CentralFiltration e c}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} (H : Stratified e δ i c)
    [BorelSpace L] [IsAddHaarMeasure ν]

/-- It suffices to take Lebesgue measure in an adapted basis of a
non-trivial graded Lie algebra. The operator quantifier here is precisely
the same as in the heat inversion lemma. -/
theorem normalised
    (ref : Nontrivial L → FischerRuzhansky.{w} A A.basis.addHaar H.central X) :
    FischerRuzhansky.{w} A ν H.central X := by
  rcases subsingleton_or_nontrivial L with s | n
  · exact on_point H
  intro _ P d p
  let μ := A.basis.addHaar
  have : IsAddHaarMeasure μ := inferInstanceAs (IsAddHaarMeasure A.basis.addHaar)
  have hp : PositiveRockland.{w} A μ H.central X P d :=
    ⟨p.degree,p.invariant,p.homogeneous,p.self,
      change_positivity (C := H.central) p.positive (isAddLeftInvariant_eq_smul μ ν),p.injective⟩
  obtain ⟨K⟩ := ref n (graded μ H A) hp
  exact ⟨K.rescale (addHaarScalarFactor_pos_of_isAddHaarMeasure ν μ)
    (isAddLeftInvariant_eq_smul ν μ)⟩

end Heat

end QINilpotent.PaperI.Estimates
