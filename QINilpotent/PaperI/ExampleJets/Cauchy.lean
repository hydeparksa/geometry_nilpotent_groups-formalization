module

public import QINilpotent.PaperI.ExampleJets.Chain
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! The Weierstrass test for successive differences in all left derivatives. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Heis
open Module Set Filter Topology
open scoped ContDiff
open Paths
open scoped NNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℕ → H → E} {u : H → E}

structure Regular (f : ℕ → H → E) : Prop where
  field : ∀ i, Field (f i)
  steps : ∀ m : ℕ, ∃ a : ℕ → ℝ, Summable a ∧
    ∀ i, Jets m (a i) (fun x => f (i+1) x - f i x)

theorem Regular.diff (h : Regular f) : Regular (fun i => D (f i)) := by
  refine ⟨fun i => (h.field i).diff,fun n => ?_⟩
  obtain ⟨a,ha,w⟩ := h.steps (n+1)
  refine ⟨a,ha,fun i => ?_⟩
  have hw := (w i).2
  have eq : D (fun x => f (i+1) x - f i x) = fun x => D (f (i+1)) x - D (f i) x := by
    have hh : Field (fun x => f (i+1) x - f i x) := ContDiff.sub (h.field _) (h.field _)
    funext x
    apply ContinuousLinearMap.ext
    intro v
    exact (hh.deriv x v).unique (((h.field (i+1)).deriv x v).sub ((h.field i).deriv x v))
  rwa [eq] at hw

omit [NormedSpace ℝ E] in
theorem uniform_limit [CompleteSpace E] {a : ℕ → ℝ}
    (ha : Summable a) (h : ∀ i x, ‖f (i+1) x - f i x‖ ≤ a i) :
    ∃ u, TendstoUniformly f u atTop := by
  let d : ℕ → H → E := fun i x => f (i+1) x - f i x
  have hd := tendstoUniformly_tsum (f := d) ha h
  refine ⟨fun x => (∑' i, d i x) + f 0 x,Metric.tendstoUniformly_iff.mpr fun ε hε => ?_⟩
  filter_upwards [tendsto_finset_range.eventually (Metric.tendstoUniformly_iff.mp hd ε hε)] with n hn
  intro x
  have hsum : ∑ i ∈ Finset.range n, d i x = f n x - f 0 x :=
    Finset.sum_range_sub (fun i => f i x) n
  specialize hn x
  rw [hsum] at hn
  simpa only [dist_eq_norm,sub_sub_eq_add_sub] using hn

theorem Regular.converges [CompleteSpace E] (h : Regular f) : ∃ u, TendstoUniformly f u atTop := by
  obtain ⟨a,ha,w⟩ := h.steps 0
  exact uniform_limit ha w

theorem Field.continuous {f : H → E} (h : Field f) : Continuous f :=
  (ContDiff.continuous h).comp H.chart.continuous

theorem Regular.continuous (h : Regular f) (t : TendstoUniformly f u atTop) : Continuous u :=
  t.continuous (Frequently.of_forall fun i => (h.field i).continuous)

theorem Regular.joint (h : Regular f) (t : TendstoUniformly f u atTop)
    {Y : Type*} {l : Filter Y} {z : Y → H} {x} {n : Y → ℕ}
    (hn : Tendsto n l atTop) (hz : Tendsto z l (𝓝 x)) :
    Tendsto (fun p => f (n p) (z p)) l (𝓝 (u x)) := by
  have hu : TendstoUniformly (f ∘ n) u l := fun s hs => hn.eventually (t s hs)
  exact hu.tendsto_comp (h.continuous t).continuousAt hz


end QINilpotent.PaperI.Examples.Heis
