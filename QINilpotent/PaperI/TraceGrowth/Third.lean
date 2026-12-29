module

public import QINilpotent.PaperI.TraceGrowth.Second

/-! The third potential has polynomial growth after subtraction of its value at the identity. No moment assumption on this additive constant is needed. -/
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


noncomputable def anchored (f : G → Hilbert μ) (g : G) := f g - f 1

omit [IsProbabilityMeasure μ] [IsTopologicalGroup G] in
theorem anchored_cont (hf : Continuous f) : Continuous (anchored f) :=
  hf.sub continuous_const

include H b₀ hr hf hp hz

theorem third_box_at : BoxCost (p₀+z+z) (sample σ (anchored sys.R.third.field)) := by
  refine potential_box H v₀ b₀ sys.R.P sys.R.strong (d := p₀+z) ?_
    (fun j => by linarith [hr j]) (sub_self _)
  intro j
  let h := sys.equations j
  let y := (sys.R.main_varies (sys.B j).i).add h.error
  refine ⟨_,y.continuous,?_,fun g =>
    (sys.R.third.derivative y _ _ (h.dM g)).sub_const (sys.R.third.field 1)⟩
  have hc := (hf.triple hf h.speed_cost T).div 3
  have he : Boxes μ σ (p₀+z) (sys.R.error (sys.B j)) :=
    ((h.affine_cost hf hp).raise (by linarith : p₀ ≤ p₀+z)).add
      (hc.raise (by linarith))
  intro K hK
  refine ((main_box_at H v₀ b₀ sys hr hf hp hz (sys.B j).i K hK).add
      (he.cost h.error K hK)).congr fun n z _ => Lp.ext ?_
  refine (Lp.coeFn_add _ _).trans ?_
  filter_upwards [y.ae (σ.act (n:ℤ) z),(sys.R.main_varies (sys.B j).i).ae (σ.act (n:ℤ) z),
    h.error.ae (σ.act (n:ℤ) z)] with ω a b c
  simp only [sample,Pi.add_apply,a,b,c]

omit hr hf hp hz
variable (hr₁ : ∀ j, r j ≤ 2) (hf₁ : Boxes μ σ 1 sys.R.f)
include hr₁ hf₁

theorem third_box : BoxCost 5 (sample σ (anchored sys.R.third.field)) := by
  convert third_box_at H v₀ b₀ sys hr₁ hf₁ zero_le_one (by norm_num) using 1
  norm_num

end QINilpotent.PaperI.Traces
