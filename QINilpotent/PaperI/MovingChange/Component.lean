module

public import QINilpotent.PaperI.MovingChange.Data
public import QINilpotent.PaperI.RegularHull.Stationary

/-! Paper I §18. On each ergodic component the first logarithmic layer
on a fixed ray recovers the first marking in all finite moments. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving.Samples
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric Measure Hull
open scoped NNReal

universe u
variable {G H : Type*} [Group G] [MetricSpace G] [Group H] [MetricSpace H]
    {L : Type u} {M : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {e : ExpChart G L} {d : ExpChart H M}
    {Ω : Type u} [TopologicalSpace Ω] {T : Motion G Ω}
    [IsTopologicalGroup G] [IsTopologicalGroup H]
    {c m : ℕ} {C : CentralFiltration e c} {D : CentralFiltration d m}
    (P : Split C) (Q : Split D) (F : Samples T e d)
    [FiniteDimensional ℝ L] [FiniteDimensional ℝ M]
    [MeasurableSpace Ω] [BorelSpace Ω] [CompactSpace Ω]
    [SecondCountableTopology Ω] {μ : ProbabilityMeasure Ω}
    (h : T.Invariant (μ : Measure Ω)) (he : T.Ergodic (μ : Measure Ω))

private noncomputable def componentHull : RegularHull (μ : Measure Ω) e d where
  shift := {
    act := T.act
    one := T.one
    mul := T.mul
    mp := h
    joint := by
      let _ := borel G
      have : BorelSpace G := ⟨rfl⟩
      let _ := e.exp.symm.secondCountableTopology
      exact T.cont.measurable
    ergodic := he }
  map := F.map
  joint := by
    let _ := borel G
    let _ := borel H
    have : BorelSpace G := ⟨rfl⟩
    have : BorelSpace H := ⟨rfl⟩
    let _ := e.exp.symm.secondCountableTopology
    exact F.cont.measurable
  based := F.based
  cocycle := F.cocycle
  metric := F.metric
  jet := F.jet
  at_zero := F.at_zero
  bounded := by
    obtain ⟨C,c⟩ := isCompact_univ.exists_bound_of_continuousOn F.jet_cont.continuousOn
    exact ⟨max 0 C,le_max_left _ _,fun ω => (c ω (mem_univ _)).trans (le_max_right _ _)⟩

variable [IsIsometricSMul H H] (v : Subdivision H)

include h he v in
theorem component (x : P.Layer 0) :
    MomentLimit (μ : Measure Ω) atTop (F.slope Q x.val) (F.first P Q μ x).val := by
  let R := F.componentHull h he
  obtain ⟨θ,eq,vel,_⟩ := R.velocity v D
  have b := vel.ergodic Q R.shift.apply R.strong P R.shift.stationary
  have lim := (R.data v).first_limit Q e (Cocycle.marking Q θ) (b.sublinear R.strong) x.val
  have mark : (F.first P Q μ x).val = Cocycle.marking Q θ x.val := by
    change Q.pr 0 ((∫ ω, F.jet ω ∂(μ : Measure Ω)) x.val) = Q.pr 0 (Mark.mean _ (θ x.val))
    rw [ContinuousLinearMap.integral_apply
      (F.jet_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    exact congrArg (Q.pr 0) ((integral_congr_ae (eq x.val)).trans (rep_real (θ x.val)).integral)
  rw [mark]
  apply (lim.comp (u := fun n : ℕ => (n,x.val)) (tendsto_id.prodMk tendsto_const_nhds)).congr
  exact Eventually.of_forall fun n => Eventually.of_forall fun ω => by
    simp only [Cocycle.piece,Cocycle.ray,Q.pr_dil,zero_add,pow_one]
    rfl

end QINilpotent.PaperI.Moving.Samples
