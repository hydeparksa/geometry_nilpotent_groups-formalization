module

public import QINilpotent.PaperI.AreaIncoming.Integrals

/-! The three additional terms in a cubic integral with incoming values. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

variable {G : Type*} [Group G] {S : Action G (Hilbert μ)}
    {x y z a b : Hilbert μ} {u v w d : ℝ} {K J : ℝ≥0∞ → ℝ}
    [IsProbabilityMeasure μ] (P : Spatial S) (U : Flow μ)

include P

theorem incoming_expand (ha : All a) (hb : All b) (hx : All x) (hy : All y) (hz : All z)
    (g : G) (s : ℝ) :
    product (incoming S U g a x s) (product (incoming S U g b y s) (S.T g (U.T s z))) =
      S.T g (U.triple x y z s) +
      (product a (S.T g (U.density y z s)) +
       (product b (S.T g (U.density x z s)) + product (product a b) (S.T g (U.T s z)))) := by
  have hf := (U.regular hx).all s
  have hg := (U.regular hy).all s
  have hh := (U.orbit hz).all s
  have hi := (U.density_regular hy hz).all s
  rw [incoming,incoming,add_product hb (P.all g hg) (P.all g hh),add_comm (product b _),
    Flow.triple,spatial_product P hf hi,Flow.density,Flow.density,
    spatial_product P hg hh,spatial_product P hf hh]
  exact expand ha (P.all g hf) (product_all (P.all g hg) (P.all g hh)) hb (P.all g hh)

theorem incoming_cubic (ha : All a) (hb : All b) (hx : All x) (hy : All y) (hz : All z)
    (g : G) (t : ℝ) :
    (∫ s in (0:ℝ)..t,
      product (incoming S U g a x s) (product (incoming S U g b y s) (S.T g (U.T s z)))) =
      S.T g (U.cubic x y z t) +
      (product a (S.T g (U.area y z t)) +
       (product b (S.T g (U.area x z t)) + product (product a b) (S.T g (U.primitive t z)))) := by
  have hf := U.density_regular hy hz
  have hg := U.density_regular hx hz
  have hh := U.orbit hz
  have hi := U.triple_regular hx hy hz
  have h1 := (Regular.fixed ha).product (hf.spatial P g)
  have h2 := (Regular.fixed hb).product (hg.spatial P g)
  have h3 := (Regular.fixed (product_all ha hb)).product (hh.spatial P g)
  change total (fun s =>
    product (incoming S U g a x s) (product (incoming S U g b y s) (S.T g (U.T s z)))) t = _
  rw [funext (incoming_expand P U ha hb hx hy hz g),
    (hi.spatial P g).total_add (h1.add (h2.add h3)),h1.total_add (h2.add h3),h2.total_add h3,
    (hf.spatial P g).total_product,(hg.spatial P g).total_product,(hh.spatial P g).total_product,
    hi.total_spatial,hf.total_spatial,hg.total_spatial,hh.total_spatial]
  rfl

end QINilpotent.PaperI.Areas
