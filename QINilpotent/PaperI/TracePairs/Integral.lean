module

public import QINilpotent.PaperI.TracePairs.Sample

/-! The ordered area estimates extend by linearity to every admissible bilinear form. -/
@[expose] public section
namespace QINilpotent.PaperI.Traces
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Loops
variable {U : Type*} [AddCommGroup U] [Module ℝ U]
    {T : Triple U ℝ} {B : Submodule ℝ U} {x y : U}
    {X Y : Submodule ℝ (Dual ℝ U)} {C : Submodule ℝ (U →ₗ[ℝ] Dual ℝ U)}
variable {Ω G L : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {Z Z' : L} {S : Action G (Hilbert μ)}
    {R : Powers.Potential S T} {A A' : Coefficients Ω U}
    {σ : DyadicLaw G} {a b d u v s t : ℝ} {l k : Dual ℝ U}
variable [IsProbabilityMeasure μ] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν] [SFinite ν] [ν.IsInvInvariant] [ν.IsMulRightInvariant]
    [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    {D q : ℝ} (t₀ : Shrinks σ e D q) (law : smoothLaw e)
    (hν : IsAddHaarMeasure (ν.map e.exp.symm))

variable (I : Letter e σ S Z a) (h : Equations R e Z A)
include t₀ law hν I h

theorem paid_integral (ha : 0 < a) (le : a ≤ d) {F : U →ₗ[ℝ] Dual ℝ U}
    (hF : F ∈ integrals e σ R Z a d) :
    Paid e ν σ μ (d-a) (fun g ω => F (R.f g ω) (A.v (R.P.shift g ω))) := by
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨l,k,s,v,rfl,hl,hs,hk,hd⟩ := hF
    have row : RowBound R e σ Z a l s :=
      ⟨hl,ray_of_box I hl ha (div_nonneg hs ha.le) (by rw [mul_div_cancel₀ _ ha.ne'])⟩
    exact paid_area I h t₀ law hν row hk ha le hd
  | zero => exact .zero
  | add _ _ _ _ hi hj => exact hi.add hj
  | smul a _ _ hi => exact hi.mul a

end QINilpotent.PaperI.Traces
