module

public import QINilpotent.PaperI.HessianList.Fields
public import QINilpotent.PaperI.HessianList.Actual

/-! The comparison equations on a list, at physical velocities and at every base point. -/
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

theorem equations [FiniteDimensional ℝ U] :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (p : Dual ℝ M),
      ∀ (kill : ∀ a ∈ fourth I, p a = 0) (R : OnList μ G d I.toSubmodule),

      ∀ J : Direction R e X, Equations (potential Q I V p kill R) e X
        (coefficients V p J.Y J.Z) := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I V p kill R J
  have hh := J.moments.sub (PolyMoments.const J.Y)
  have he := hh.linear (V.s.comp V.p)
  have hm := hh.sub he
  have hj := J.moments.sub ((PolyMoments.const (1/2 : ℝ)).smul he)
  have hf : Varies μ (fun g ω => delta V (R.ref g) (R.F.b g ω)) :=
    (R.log.sub R.vary_ref).map V.p
  refine {
    velocity := fun l => hh.linear (l.comp V.p)
    fixed := hm.linear p
    linear := fun i => hj.linear (secondRow V p i)
    lower := fun i => hm.linear (secondRow V p i)
    error := hf.weak V p J.vary J.Y
    interior := fun i => hf.ordered V p J.vary J.Y i
    df := ?_
    dk := fun i g => k_rate Q I V p kill (J.passage g) i
    dM := fun g => M_rate Q I V p kill (J.passage g)
    ordered := fun i g => ordered_rate Q I V p kill (J.passage g) i }
  intro l g
  let r := J.passage g
  apply (r.raw.linear (l.comp V.p)).congr _ (ae_eq_refl _) (ae_eq_refl _)
  intro t
  exact (r.first (D := D) (pairing_layers D I V p kill 0) t).mono
    fun _ h => congrArg l h

end QINilpotent.PaperI.Powers
