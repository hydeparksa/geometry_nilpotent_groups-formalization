module

public import QINilpotent.PaperI.HessianList.Equations

/-! The physical comparison satisfies both increment laws on the group of letters. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry

variable {Ω G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [Group H] [TopologicalSpace H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] {d : ExpChart H M}
    {N : Submodule ℝ M} {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {X : L}
variable {U : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ} {S : Action G (Hilbert μ)}
variable [IsProbabilityMeasure μ] [FiniteDimensional ℝ M] [IsTopologicalGroup H]
    {m : ℕ} {D : CentralFiltration d m} (Q : Split D)

omit [IsProbabilityMeasure μ] [FiniteDimensional ℝ M] [IsTopologicalGroup H] in
theorem OnList.ref_product (R : OnList μ G d N) (g h : G) :
    R.ref (g*h) = d.product (R.ref g,R.ref h) := by
  simp only [OnList.ref,ExpChart.product,d.exp.apply_symm_apply,map_mul]

noncomputable def potential :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (p : Dual ℝ M),
      ∀ (_kill : ∀ a ∈ fourth I, p a = 0) (R : OnList μ G d I.toSubmodule),

        Potential R.S (tensor V p) := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I V p kill R
  let K := fun g ω => comparison d (V.s.comp V.p) (R.ref g) (R.F.b g ω)
  have hk : Varies μ K := R.vary_log Q _
  refine {
    P := R.acts.spatial
    strong := R.strong
    x := fun g => V.p (R.ref g)
    f := fun g ω => delta V (R.ref g) (R.F.b g ω)
    k := fun i g ω => secondRow V p i (K g ω)
    M := fun g ω => p (K g ω)
    first := (R.log.sub R.vary_ref).map V.p
    second := fun i => hk.map _
    third := hk.map p
    add := ?_
    rebase := ?_ }
  · intro g h
    filter_upwards [R.F.rule g h,R.mem g,(R.F.mp g).quasiMeasurePreserving.ae (R.mem h)]
      with ω he hg hh
    rw [he,R.ref_product]
    exact delta_product D I V _ (R.image g) _ hg _ (R.image h) _ hh
  · intro i g h
    filter_upwards [R.F.rule g h,R.mem g,(R.F.mp g).quasiMeasurePreserving.ae (R.mem h)]
      with ω he hg hh
    simp only [K,he,R.ref_product]
    exact rebase D I V p kill _ (R.image g) _ hg _ (R.image h) _ hh i

end QINilpotent.PaperI.Powers
