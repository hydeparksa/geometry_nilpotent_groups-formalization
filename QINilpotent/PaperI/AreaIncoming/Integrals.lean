module

public import QINilpotent.PaperI.AreaCosts.Theorem

/-! An incoming value is constant along the interval. Integrating it leaves a fresh increment. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

variable {G : Type*} [Group G] {S : Action G (Hilbert μ)}
    {x y z a b : Hilbert μ} {u v w d : ℝ} {K J : ℝ≥0∞ → ℝ}
    [IsProbabilityMeasure μ] (P : Spatial S) (U : Flow μ)

include P in
theorem Regular.spatial {f : ℝ → Hilbert μ} (h : Regular f) (g : G) :
    Regular (fun t => S.T g (f t)) := by
  intro t
  exact ((h t).shift (P.mp g)).congr
    (Eventually.of_forall fun s => (P.apply _ (f s)).symm) (P.apply _ (f t)).symm

omit [IsProbabilityMeasure μ] in
theorem Regular.total_spatial {f : ℝ → Hilbert μ} (h : Regular f) (g : G) (t : ℝ) :
    Areas.total (fun u => S.T g (f u)) t = S.T g (Areas.total f t) :=
  (S.T g).intervalIntegral_comp_comm (h.continuous.intervalIntegrable _ _)

noncomputable def incoming (S : Action G (Hilbert μ)) (U : Flow μ) (g : G)
    (a x : Hilbert μ) (t : ℝ) := a + S.T g (U.primitive t x)

include P in
theorem incoming_regular (ha : All a) (hx : All x) (g : G) :
    Regular (incoming S U g a x) :=
  (Regular.fixed ha).add ((U.regular hx).spatial P g)

include P in
theorem incoming_area (ha : All a) (hx : All x) (hy : All y) (g : G) (t : ℝ) :
    (∫ s in (0:ℝ)..t, product (incoming S U g a x s) (S.T g (U.T s y))) =
      product a (S.T g (U.primitive t y)) + S.T g (U.area x y t) := by
  have h1 := U.regular hx
  have h2 := U.orbit hy
  have h3 := U.density_regular hx hy
  have he (s : ℝ) : product (incoming S U g a x s) (S.T g (U.T s y)) =
      product a (S.T g (U.T s y)) + S.T g (U.density x y s) := by
    rw [incoming,Flow.density,add_product ha (P.all g (h1.all s)) (P.all g (h2.all s)),
      spatial_product P (h1.all s) (h2.all s)]
  change total (fun s => product (incoming S U g a x s) (S.T g (U.T s y))) t = _
  rw [funext he, ((Regular.fixed ha).product (h2.spatial P g)).total_add (h3.spatial P g),
    (h2.spatial P g).total_product,h2.total_spatial,h3.total_spatial]
  rfl

end QINilpotent.PaperI.Areas
