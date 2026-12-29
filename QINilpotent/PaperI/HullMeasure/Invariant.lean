module

public import QINilpotent.PaperI.HullMeasure.Averages
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-! An invariant law for a compact nilpotent action. Averaging one extra translation rules out a maximal proper stabilizer by the normalizer condition. -/
@[expose] public section
namespace QINilpotent.PaperI.Hull
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Metric

variable {G Ω : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω]

namespace Motion
variable (T : Motion G Ω)
variable [CompactSpace Ω] [T2Space Ω] [SecondCountableTopology Ω]

theorem normalize_laws {D : Subgroup G} (hne : (T.laws D).Nonempty) {g : G}
    (hg : g ∈ Subgroup.normalizer (D : Set G)) :
    ∃ ν ∈ T.laws D, g ∈ T.stabilizer ν := by
  obtain ⟨ν,hν⟩ := hne
  let u (i : ℕ) := T.push (g^i) ν
  have hu : ∀ i, u i ∈ T.laws D := fun i =>
    T.push_laws hν (Subgroup.pow_mem _ hg i)
  obtain ⟨ρ,hρ,hpt⟩ := (T.laws_closed D).isCompact.exists_mapClusterPt
    (f := atTop) (u := average u) (le_principal_iff.mpr
      (show ∀ᶠ n in atTop, average u n ∈ T.laws D from Eventually.of_forall (T.average_laws hu)))
  obtain ⟨φ,hφ,t⟩ := mapClusterPt_iff_ultrafilter.mp hpt
  refine ⟨ρ,hρ,show T.push g ρ = ρ from ?_⟩
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  have c := ProbabilityMeasure.continuous_integral_of_compactSpace f
  have t' := ((c.comp (T.push_cont g)).sub c).continuousAt.tendsto.comp t
  exact sub_eq_zero.mp (tendsto_nhds_unique t'
    ((T.average_boundary g ν f.toContinuousMap).mono_left hφ))

theorem invariant_probability [Nonempty Ω] [Group.IsNilpotent G] :
    (T.laws ⊤).Nonempty := by
  obtain ⟨D,hD,hmax⟩ := T.maximal_stabilizer
  have h : Subgroup.normalizer (D : Set G) ≤ D := by
    intro g hg
    obtain ⟨ν,hν,hg⟩ := T.normalize_laws hD hg
    exact hmax ν hν hg
  have eq : D = ⊤ := by
    by_contra hn
    exact (Group.normalizerCondition_of_isNilpotent D (lt_top_iff_ne_top.mpr hn)).not_ge h
  exact eq ▸ hD

end Motion

end QINilpotent.PaperI.Hull
