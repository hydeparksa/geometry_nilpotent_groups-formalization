module

public import QINilpotent.PaperI.UpperTerms.Product

/-! Only regular readings enter the term with a stationary second velocity. -/
@[expose] public section
namespace QINilpotent.PaperI.Upper
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Ordered
open scoped RealInnerProductSpace

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    {Ω G L : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {σ : DyadicLaw G} {d s : ℝ} {S : Action G (Hilbert μ)}
    {R : Potential S T} [IsProbabilityMeasure μ] [MeasurableSpace G] [BorelSpace G]
    {ν : Measure G} [IsFiniteMeasureOnCompacts ν] [MeasurableSpace L]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Diagonal T ι)
    {X : L} {B : Coefficients Ω U} (E : Equations R e X B)
    {τ : U →ₗ[ℝ] Dual ℝ U} (j : Loops.SplitLinear μ T B 0 τ)

theorem regular_expansion (l : Dual ℝ U) (hl : ∀ x ∈ T.first, l x = 0) (v : U) :
    l v = ∑ i, A.x i v * l (A.e i) := by
  conv_lhs => rw [A.expansion v]
  rw [map_add,hl _ (T.common_le_first (A.hidden_mem v)),add_zero,_root_.map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_add,map_smul,map_smul,hl _ (A.s_mem i),smul_zero,add_zero,smul_eq_mul]

omit [IsProbabilityMeasure μ] in
include j in
theorem linear_expansion : ∀ᵐ ω ∂μ, ∀ x, B.l ω x =
    τ x B.i + τ x (B.v ω)/2 + ∑ i, A.x i x * B.lower (A.e i) ω := by
  filter_upwards [j] with ω hw
  obtain ⟨l,hk,hz,he⟩ := hw
  intro x
  simp_rw [he x,LinearMap.zero_apply,add_zero,hk,← regular_expansion A l hz x]

include E in
theorem lower_sum (box : ∀ i, BoxCost s (sample σ (R.row (A.x i)))) (lt : s < d) :
    Paid e ν σ μ d (fun g ω =>
      ∑ i, A.x i (R.f g ω) * B.lower (A.e i) (R.P.shift g ω)) :=
  Paid.all fun i => lower_product (box i) (E.lower (A.e i)) lt

end QINilpotent.PaperI.Upper
