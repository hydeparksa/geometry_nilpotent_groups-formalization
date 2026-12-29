module

public import QINilpotent.PaperI.UpperFactors.Moment

/-! Random coefficients are applied to the weak pairings after the test. They need no uniform bound in the probability variable. -/
@[expose] public section
namespace QINilpotent.PaperI.Upper
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Ordered
open scoped RealInnerProductSpace

variable {G L Ω : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Family e μ} {x : Hilbert μ} {s d : ℝ}

noncomputable def factor (hx : All x) (h : Moments f) : Family e μ := fun n => {
  toFun := fun φ => product x (f n φ)
  map_add' := fun φ ψ => by rw [map_add,product_add hx (h n φ) (h n ψ)]
  map_smul' := fun a φ => by rw [map_smul,product_smul hx (h n φ),RingHom.id_apply] }

theorem factor_ae (hx : All x) (h : Moments f) (n) (φ : Kernel e) :
    ⇑(factor hx h n φ) =ᵐ[μ] fun ω => x ω * f n φ ω := product_ae hx (h n φ)

theorem factor_sub (hx : All x) (h : Moments f) (k : Moments g) :
    factor hx (h.sub k) = factor hx h - factor hx k := by
  funext n
  exact LinearMap.ext fun φ => product_sub hx (h n φ) (k n φ)

theorem factor_height (hx : All x) (h : Moments f) (s : ℝ) :
    factor hx (h.height s) = atHeight s (factor hx h) := by
  funext n
  exact LinearMap.ext fun φ => product_smul hx (h n φ) _

theorem factor_high [MeasurableSpace L] {ν : Measure L} (hx : PolyMoments μ x) (h : Moments f)
    (test : High (Square μ) ν f) : High (Square μ) ν (factor hx.all h) := by
  obtain ⟨m,e⟩ := test
  refine ⟨m,fun K hK => ?_⟩
  obtain ⟨b,B,hB,a⟩ := e K hK
  refine ⟨b,_,hB.mul hx.abs,fun φ hs hc ht n => ?_⟩
  filter_upwards [a φ hs hc ht n,factor_ae hx.all h n φ] with ω ho he
  rw [he,abs_mul]
  exact mul_le_mul_of_nonneg_left ho (abs_nonneg _)

end QINilpotent.PaperI.Upper
