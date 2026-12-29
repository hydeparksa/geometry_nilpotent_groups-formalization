module

public import QINilpotent.PaperI.TracePairs.Rows

/-! Two different budgets for bilinear expressions. An undifferentiated product uses a box twice. An ordered area uses one fresh slot. -/
@[expose] public section
namespace QINilpotent.PaperI.Traces
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Loops
open Transport
variable {U : Type*} [AddCommGroup U] [Module ℝ U]
    {T : Triple U ℝ} {B : Submodule ℝ U} {x y : U}
    {X Y : Submodule ℝ (Dual ℝ U)} {C : Submodule ℝ (U →ₗ[ℝ] Dual ℝ U)}
variable {Ω G L : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {Z Z' : L} {S : Action G (Hilbert μ)}
    {R : Powers.Potential S T} {A A' : Coefficients Ω U}
    {σ : DyadicLaw G} {a b d u v s t : ℝ} {l k : Dual ℝ U}

def products (σ : DyadicLaw G) (R : Powers.Potential S T) (d : ℝ) :
    Submodule ℝ (U →ₗ[ℝ] Dual ℝ U) :=
  Submodule.span ℝ {F | ∃ l k : Dual ℝ U, ∃ s t : ℝ, F = l.smulRight k ∧
    BoxCost s (sample σ (R.row l)) ∧ BoxCost t (sample σ (R.row k)) ∧ s+t ≤ d}

def integrals (e : ExpChart G L) (σ : DyadicLaw G) (R : Powers.Potential S T)
    (Z : L) (a d : ℝ) : Submodule ℝ (U →ₗ[ℝ] Dual ℝ U) :=
  Submodule.span ℝ {F | ∃ l k : Dual ℝ U, ∃ s t : ℝ, F = l.smulRight k ∧
    BoxCost s (sample σ (R.row l)) ∧ 0 ≤ s ∧
    RayPower e (fun g p => size p (R.row k g)) Z (t/a) ∧ s+t < d}

theorem OnBox.product (h : OnBox σ R X s) (j : OnBox σ R Y t) (hd : s+t ≤ d) :
    Pairs (products σ R d) X Y :=
  fun l hl k hk => Submodule.subset_span ⟨l,k,s,t,rfl,h _ hl,j _ hk,hd⟩

theorem OnBox.integral (h : OnBox σ R X s) (j : OnArm e R Z a Y t)
    (hs : 0 ≤ s) (hd : s+t < d) :
    Pairs (integrals e σ R Z a d) X Y :=
  fun l hl k hk => Submodule.subset_span ⟨l,k,s,t,rfl,h _ hl,hs,j _ hk,hd⟩

theorem products_le (h : d ≤ u) : products σ R d ≤ products σ R u := by
  apply Submodule.span_le.mpr
  rintro _ ⟨l,k,s,t,rfl,hl,hk,hd⟩
  exact Submodule.subset_span ⟨l,k,s,t,rfl,hl,hk,hd.trans h⟩

theorem integrals_le (h : d ≤ u) : integrals e σ R Z a d ≤ integrals e σ R Z a u := by
  apply Submodule.span_le.mpr
  rintro _ ⟨l,k,s,t,rfl,hl,hs,hk,hd⟩
  exact Submodule.subset_span ⟨l,k,s,t,rfl,hl,hs,hk,hd.trans_le h⟩

end QINilpotent.PaperI.Traces
