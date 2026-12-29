module

public import QINilpotent.PaperI.HessianMoment.Passage

/-! The k and M equations, with moment derivatives taken at an arbitrary incoming point. -/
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

theorem k_rate :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (p : Dual ℝ M),
      (∀ a ∈ fourth I, p a = 0) →
      ∀ r : Passage d μ I.toSubmodule,
      let K := comparison d (V.s.comp V.p)
      let f := fun ω => delta V r.a (r.b ω)
      ∀ i : U, Rate μ (fun t ω => secondRow V p i (K (r.ref t) (r.actual t ω)))
        (fun ω => secondRow V p i (K r.a (r.b ω)))
        (fun ω => kRhs V p i (f ω) r.Y (r.Z ω)) := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I V p kill r K f i
  have hh := r.rate Q (pairing_layers D I V p kill i) V.s
  apply (hh.linear (secondRow V p i)).congr (fun _ => ae_eq_refl _) (ae_eq_refl _)
  filter_upwards [r.hb.2,r.hZ] with ω hb hZ
  exact tangent_second D I V p kill _ (comparison_mem D I V _ r.ha _ hb) (f ω)
    r.Y r.hY _ hZ i

theorem M_rate :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (p : Dual ℝ M),
      (∀ a ∈ fourth I, p a = 0) →
      ∀ r : Passage d μ I.toSubmodule,
      let K := comparison d (V.s.comp V.p)
      let f := fun ω => delta V r.a (r.b ω)
      Rate μ (fun t ω => p (K (r.ref t) (r.actual t ω)))
        (fun ω => p (K r.a (r.b ω)))
        (fun ω => principal V p (V.p r.Y) (f ω) (K r.a (r.b ω)) +
          weakTerm V p (f ω) r.Y (r.Z ω)) := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I V p kill r K f
  have hh := r.rate Q (pairing_layers D I V p kill 0) V.s
  apply (hh.linear p).congr (fun _ => ae_eq_refl _) (ae_eq_refl _)
  filter_upwards [r.hb.2,r.hZ] with ω hb hZ
  exact tangent_third D I V p kill _ (comparison_mem D I V _ r.ha _ hb) (f ω)
    r.Y r.hY _ hZ

end QINilpotent.PaperI.Powers
