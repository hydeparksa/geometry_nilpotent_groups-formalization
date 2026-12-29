module

public import QINilpotent.PaperI.AuditHull.Metric
public import QINilpotent.PaperI.AuditHull.Properties
public import QINilpotent.PaperI.RegularHull.Data

/-! The compact family yields a regular ergodic hull in the sense of the introduction. The logarithmic velocity in the marked theorem is the differential of each sample. -/
@[expose] public section
namespace QINilpotent.PaperI.Hull
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Metric Geometry
universe u
variable {G H : Type*} [Group G] [MetricSpace G] [IsIsometricSMul G G] [Group H] [MetricSpace H] [IsIsometricSMul H H]
    {L : Type u} {M : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {e : ExpChart G L} {d : ExpChart H M}
variable [IsTopologicalGroup G] [IsTopologicalGroup H]
    (T : Family e d (unitBall G) (unitBall H)) (u : Subdivision G) (v : Subdivision H)

namespace Family

variable {Ω : Type u} [TopologicalSpace Ω] [CompactSpace Ω] [SecondCountableTopology Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (π : Ω ≃ₜ T.carrier) (inv : (T.motion π).Invariant μ) (erg : (T.motion π).Ergodic μ)

noncomputable def asRegular : RegularHull μ e d where
  shift := {
    act := (T.motion π).act
    one := (T.motion π).one
    mul := (T.motion π).mul
    mp := inv
    joint := by
      let _ := borel G
      have : BorelSpace G := ⟨rfl⟩
      let _ := e.exp.symm.secondCountableTopology
      exact (T.motion π).cont.measurable
    ergodic := erg }
  map ω := (π ω).val
  joint := by
    let _ := borel G
    let _ := borel H
    have : BorelSpace G := ⟨rfl⟩
    have : BorelSpace H := ⟨rfl⟩
    let _ := e.exp.symm.secondCountableTopology
    exact (T.evaluation π).measurable
  based := T.based π
  cocycle ω g k := by
    change (π ω).val (g*k) = (π ω).val g * (π ((T.motion π).act g ω)).val k
    rw [T.rebase π]
    exact (mul_inv_cancel_left _ _).symm
  metric := ⟨_,_,fun ω => metric_of_word u v (T.qi _ (π ω).property)⟩
  jet := T.jet π
  at_zero ω a := T.line_derivative π a ω
  bounded := by
    obtain ⟨C,c⟩ := isCompact_univ.exists_bound_of_continuousOn (T.jet_cont π).continuousOn
    exact ⟨max 0 C,le_max_left _ _,fun ω => (c ω (mem_univ _)).trans (le_max_right _ _)⟩

omit [IsIsometricSMul G G] [IsIsometricSMul H H] [CompactSpace Ω] [SecondCountableTopology Ω] [MeasurableSpace Ω] [BorelSpace Ω] in
theorem frame_jet (ω : Ω) (g : G) :
    frame e d (π ω).val 0 0 g = T.jet π ((T.motion π).act g ω) := by
  simp only [frame,jet,log,T.rebase π,rebased]
  rfl

variable [FiniteDimensional ℝ M] {c : ℕ} (C : CentralFiltration e c)

include T u v C in
theorem full_hull (hne : T.carrier.Nonempty) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (A : RegularHull μ e d), range A.map = T.carrier ∧
        (∀ ω, SmoothSample e d (A.map ω)) ∧ UniformFrames e d A.map ∧
        ∀ ω x, frame e d (A.map ω) 0 0 x = A.jet (A.shift.act x ω) := by
  obtain ⟨Ω,tΩ,co,sep,cnt,⟨π⟩⟩ := Family.model.{u,_,_,_,_} T
  let _ := borel Ω
  have : BorelSpace Ω := ⟨rfl⟩
  have : Nonempty Ω := ⟨π.symm ⟨hne.choose,hne.choose_spec⟩⟩
  have : Group.IsNilpotent G := Cuts.nilpotent C
  obtain ⟨μ,hμ,inv,erg⟩ := (T.motion π).ergodic_probability
  refine ⟨Ω,_,μ,hμ,T.asRegular u v π inv erg,?_,fun ω =>
    Atlas.Fits.smooth_sample T.law T.out (T.fits _ (π ω).property),
    T.atlas.uniform_frames T.law T.out _ (fun ω => T.fits _ (π ω).property),T.frame_jet π⟩
  apply Set.ext
  intro f
  constructor
  · rintro ⟨ω,rfl⟩
    exact (π ω).property
  intro m
  refine ⟨π.symm ⟨f,m⟩,?_⟩
  exact congrArg Subtype.val (π.apply_symm_apply _)

end Family

end QINilpotent.PaperI.Hull
