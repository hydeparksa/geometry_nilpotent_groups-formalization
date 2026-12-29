module

public import QINilpotent.PaperI.HessianMoment.Equations

/-! The derivative of the principal part is the ordered first line of the Hessian, in all moments. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : Submodule ℝ M} {U : Type*} [AddCommGroup U] [Module ℝ U]
variable [IsProbabilityMeasure μ] {D : CentralFiltration d m} (Q : Split D)

include Q

theorem ordered_rate :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (p : Dual ℝ M),
      (∀ a ∈ fourth I, p a = 0) →
      ∀ r : Passage d μ I.toSubmodule,
      let K := comparison d (V.s.comp V.p)
      let f := fun ω => delta V r.a (r.b ω)
      ∀ i : U, Rate μ (fun t ω => principal V p i (delta V (r.ref t) (r.actual t ω))
          (K (r.ref t) (r.actual t ω)))
        (fun ω => principal V p i (f ω) (K r.a (r.b ω)))
        (fun ω => ordered V p i (f ω) r.Y (r.Z ω)) := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I V p kill r K f i
  have hh := rate_principal (tensor V p) V.p i r.raw (k_rate Q I V p kill r i)
  apply hh.congr _ (ae_eq_refl _)
  · exact Eventually.of_forall fun ω => ordered_identity V p i (f ω) _ _
  · intro t
    filter_upwards [r.first (D := D) (pairing_layers D I V p kill i) t] with ω he
    simp only [principal,delta,he,K]

end QINilpotent.PaperI.Powers
