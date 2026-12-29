module

public import QINilpotent.PaperI.LoopProjected.Fee

/-! The second increment of a passive mark vanishes on every free list, since each letter has zero derivative there. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
variable {Ω G L U : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {w : Bool → L} {P : G →* G} (π : Projection e w P)
    [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ} {S : Action G (Hilbert μ)}
    {A : Coefficients Ω U} {R : Potential S T}

variable [IsProbabilityMeasure μ] [IsTopologicalGroup G] {X : L} {x : U}
    {y : Dual ℝ U} {τ : U →ₗ[ℝ] Dual ℝ U}

omit [IsProbabilityMeasure μ] [IsTopologicalGroup G] in
theorem passive_derivative (h : Equations R e X A) (j : SplitLinear μ T A y τ)
    (hx : x ∈ T.first) (g : G) :
    HasDerivAt (fun t : ℝ => (R.second x).field (g * e.exp (t • X))) 0 0 := by
  refine (h.dk x g).origin (fun _ => (R.second x).ae _) ?_
  filter_upwards [(R.P.mp g).quasiMeasurePreserving.ae j,Lp.coeFn_zero ℝ 2 μ] with ω hj hz
  obtain ⟨l,hl,hl',_⟩ := hj
  simp only [hz,Pi.zero_apply,Potential.kVelocity,hl,hl' x hx,T.mem_first.mp hx,zero_add]

variable [FiniteDimensional ℝ L] [FiniteDimensional ℝ U]
    {V κ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {r : ℕ} (H : Stratified e δ i r)
    [Fintype κ] (v : Basis κ ℝ V)
    {m : κ → U} {z : κ → Dual ℝ U}
    {f : Dual ℝ U → G → Hilbert μ} {k : U → G → ℝ≥0∞ → ℝ}
    (tr : Trial S e (fun j => i (v j)) m z T f k)

include H in
omit [IsProbabilityMeasure μ] in
theorem passive_zero (hx : x ∈ T.first) (g : G) : tr.R.k x g =ᵐ[μ] 0 := by
  obtain ⟨_,j⟩ := tr.terms
  have he : (tr.R.second x).field g = 0 := by
    refine travel_induction H v (P := fun y => (tr.R.second x).field y = 0)
      (second_one _ _) ?_ g
    intro y hy n t
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
      (fun s _ => line_derivative (passive_derivative (tr.equations n) (j n) hx) y s)
      (intervalIntegrable_const)
    simpa only [Areas.along,zero_smul,e.zero,mul_one,hy,sub_zero,intervalIntegral.integral_zero] using hh.symm
  refine ((tr.R.second x).ae g).symm.trans ?_
  rw [he]
  exact Lp.coeFn_zero _ _ _

end QINilpotent.PaperI.Loops
