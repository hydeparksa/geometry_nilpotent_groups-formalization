module

public import QINilpotent.PaperI.HullAction.Koopman
public import QINilpotent.PaperI.HullAction.Realise
public import QINilpotent.PaperI.HullVelocity.Convergence

/-! The logarithms of hull evaluations define a cocycle with compact bounds and a continuous velocity field. -/
@[expose] public section
namespace QINilpotent.PaperI.Hull
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Metric

open Geometry

universe u
variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    {L : Type u} {M : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {e : ExpChart G L} {d : ExpChart H M}
variable [IsTopologicalGroup G] [IsTopologicalGroup H]
    {B : Set G} {R : Set H} (T : Family e d B R)
variable {Ω : Type u} [TopologicalSpace Ω] (π : Ω ≃ₜ T.carrier)

variable [MeasurableSpace Ω] [BorelSpace Ω] [CompactSpace Ω] [SecondCountableTopology Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (inv : (T.motion π).Invariant μ)

namespace Family

omit [MeasurableSpace Ω] [BorelSpace Ω] [CompactSpace Ω] [SecondCountableTopology Ω] in
theorem slice_cont (g : G) : Continuous (T.log π g) :=
  (T.log_cont π).comp (continuous_const.prodMk continuous_id)

noncomputable def data : Cocycle μ G d where
  b := T.log π
  shift := (T.motion π).act
  mp := inv
  moments g := (compact_moments μ (T.slice_cont π g)).all
  rule g k := ae_of_all _ (T.log_rule π g k)

theorem acts : (T.data π inv).Acts inv.koopman := inv.apply

theorem joint : (T.data π inv).Joint := by
  let _ := borel G
  let _ := borel M
  have : BorelSpace G := ⟨rfl⟩
  have : BorelSpace M := ⟨rfl⟩
  let _ := e.exp.symm.secondCountableTopology
  exact (T.log_cont π).measurable

theorem data_map (ω : Ω) : (T.data π inv).map ω = (π ω).val := by
  ext g
  exact d.exp.apply_symm_apply _

theorem word (ω : Ω) : WordQI B R T.constant ((T.data π inv).map ω) := by
  rw [T.data_map π inv]
  exact T.qi _ (π ω).property

variable [FiniteDimensional ℝ M]

theorem bounded : OnCompacts μ (T.data π inv).b := by
  apply OnCompacts.of_bounded
  intro K hK
  exact ⟨_,(hK.prod isCompact_univ).image (T.log_cont π),
    fun g hg => ae_of_all _ fun ω => ⟨(g,ω),⟨hg,mem_univ _⟩,rfl⟩⟩

omit [MeasurableSpace Ω] [BorelSpace Ω] [CompactSpace Ω] [SecondCountableTopology Ω]
    [FiniteDimensional ℝ M] in
theorem jet_slice (a : L) : Continuous (fun ω => T.jet π ω a) :=
  (T.jet_cont π).clm_apply continuous_const

theorem field (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ∃ θ : L →ₗ[ℝ] Values M (Hilbert μ), ∀ a,
      (fun ω => T.jet π ω a) =ᵐ[μ] rep (θ a) ∧ PolyMoments μ (rep (θ a)) := by
  have h a := compact_moments μ (T.jet_slice π a)
  obtain ⟨θ,hθ,_⟩ := fields (fun a => (h a).all)
    (fun a b => ae_of_all _ fun ω => map_add (T.jet π ω) a b)
    (fun t a => ae_of_all _ fun ω => map_smul (T.jet π ω) t a)
  exact ⟨θ,fun a => ⟨(hθ a).unique (rep_real _),(h a).congr ((hθ a).unique (rep_real _))⟩⟩

end Family

end QINilpotent.PaperI.Hull
