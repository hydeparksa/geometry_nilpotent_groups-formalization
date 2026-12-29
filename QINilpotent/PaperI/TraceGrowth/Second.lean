module

public import QINilpotent.PaperI.TraceGrowth.Box

/-! The second increments grow at most cubically on a list of weights at most two. This bound supplies an initial order for both drift and heat. -/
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
variable [IsProbabilityMeasure μ] [IsTopologicalGroup G] {K : Set G}
    {f h : G → Hilbert μ}
variable {V κ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Fintype κ] [FiniteDimensional ℝ L]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {n : ℕ} (H : Stratified e δ i n)
    (v₀ : Basis κ ℝ V) {r : κ → ℝ} (b₀ : Letters σ e (fun j => i (v₀ j)) r)
variable [FiniteDimensional ℝ U] {p : κ → U} {g : Dual ℝ U → G → Hilbert μ}
    (sys : System S e (fun j => i (v₀ j)) p T g)
    {p₀ z : ℝ} (hr : ∀ j, r j ≤ z) (hf : Boxes μ σ p₀ sys.R.f)
    (hp : 0 ≤ p₀) (hz : p₀ ≤ z)

include H b₀ hr hf hp hz

omit hz in
theorem second_box_at (x : U) : BoxCost (p₀+z) (sample σ (sys.R.second x).field) := by
  refine potential_box H v₀ b₀ sys.R.P sys.R.strong (d := p₀) ?_
    (fun j => by linarith [hr j]) (second_one _ _)
  intro j
  let h := sys.equations j
  let l := (T.T x).flip (sys.B j).i
  refine ⟨_,(unmarked_varies h x).continuous.add (sys.R.regular l).continuous,
    ?_,second_rate h x⟩
  intro K hK
  exact (unmarked_box h hf hp x K hK).add ((hf.map l).cost (sys.R.first.map l) K hK)

theorem main_box_at (x : U) : BoxCost (p₀+z) (sample σ (sys.R.main_varies x).field) := by
  have hh := (hf.triple hf (Boxes.fixed x) T).div 2
  let y := (sys.R.first.triple sys.R.first (.fixed x) T).div 2
  intro K hK
  have h1 := second_box_at H v₀ b₀ sys hr hf hp x K hK
  have h2 := (hh.cost y K hK).raise (d := p₀+z) (by linarith)
  refine (h2.sub h1).congr fun n z _ => Lp.ext ?_
  refine (Lp.coeFn_sub _ _).trans ?_
  filter_upwards [y.ae (σ.act (n:ℤ) z),(sys.R.second x).ae (σ.act (n:ℤ) z),
    (sys.R.main_varies x).ae (σ.act (n:ℤ) z)] with ω a b c
  simp only [sample,Pi.sub_apply,a,b,c,Potential.main,sub_eq_neg_add]

omit hr hf hp hz
variable (hr₁ : ∀ j, r j ≤ 2) (hf₁ : Boxes μ σ 1 sys.R.f)
include hr₁ hf₁

theorem second_box (x : U) : BoxCost 3 (sample σ (sys.R.second x).field) := by
  convert second_box_at H v₀ b₀ sys hr₁ hf₁ zero_le_one x using 1
  norm_num

theorem main_box (x : U) : BoxCost 3 (sample σ (sys.R.main_varies x).field) := by
  convert main_box_at H v₀ b₀ sys hr₁ hf₁ zero_le_one (by norm_num) x using 1
  norm_num

end QINilpotent.PaperI.Traces
