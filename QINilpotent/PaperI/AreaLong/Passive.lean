module

public import QINilpotent.PaperI.AreaLong.Heights

/-! A passive first slot has zero unmarked integral. Its marked quadratic only uses regular coordinates. -/
@[expose] public section
namespace QINilpotent.PaperI.Exterior.Long
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers Loops
variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    [Fintype ι] [DecidableEq ι] (A : Ordered.Diagonal T ι)
    {s a b : ℝ}

variable {Ω G L : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {Y Z : L} {S : Action G (Hilbert μ)}
    {R : Potential S T} {B B' : Coefficients Ω U} {σ : DyadicLaw G}
    [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]
    {y z : Dual ℝ U} {τ : U →ₗ[ℝ] Dual ℝ U}

theorem passive_arm (h : Equations R e Y B) (terms : SplitLinear μ T B y τ)
    {x : U} (hx : x ∈ T.first) : ArmCost 0 (K₀ h x) := by
  have he (g : G) : (unmarked_varies h x).field g = 0 := by
    apply Lp.ext
    filter_upwards [(unmarked_varies h x).ae g,Lp.coeFn_zero ℝ 2 μ,
      (R.P.mp g).quasiMeasurePreserving.ae terms] with ω a b c
    obtain ⟨l,hl,hk,_⟩ := c
    rw [a,b]
    simp only [unmarked,hl,hk x hx,T.mem_first.mp hx,Pi.zero_apply,zero_add]
  refine ⟨_,Allowance.const 0 le_rfl,fun _ _ t _ => ?_⟩
  simp only [K₀,Areas.based,Areas.total,Areas.along,he,intervalIntegral.integral_zero,zero_mul]
  exact Bound.zero

variable [MeasurableSpace G] [BorelSpace G] {ν : Measure G} [IsFiniteMeasureOnCompacts ν]
    [MeasurableSpace L]

variable (passive : ∀ x ∈ T.first, ∀ g, R.k x g =ᵐ[μ] 0)

include passive in
theorem main_paid (m : Loops.Measured σ R A.coordinates (weight s)) (hs : 3 < s)
    (j : ι) : Paid e ν σ μ s (R.main (A.s j)) := by
  have b := paid_quadratic (e := e) (ν := ν) m _ (marked A s j)
    (show xcost s + xcost s < s by unfold xcost; linarith)
  refine paid_congr (b.mul (1/2)) ?_
  intro g
  filter_upwards [passive _ (A.s_mem j) g] with ω hh
  simp only [Potential.main,hh,Pi.zero_apply]
  ring

include passive in
omit [FiniteDimensional ℝ U] [IsProbabilityMeasure μ] in
theorem other_paid : Paid e ν σ μ s (R.main 0) := by
  refine paid_congr .zero ?_
  intro g
  filter_upwards [passive _ T.first.zero_mem g] with ω hh
  simp [Potential.main,hh]

end QINilpotent.PaperI.Exterior.Long
