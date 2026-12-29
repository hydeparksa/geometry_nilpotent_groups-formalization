module

public import QINilpotent.PaperII.ShortProbes.Forms

/-! The relative jet in the real direction determines each parameter in turn. Its complex derivative only involves earlier parameters. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Stratified Admissible Flow Variation MatrixGroup Orbit RowCriterion
open Complex
variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] {J : Subgroup (V ≃ₗ[ℝ] V)}
    {T : Submodule ℝ (V →L[ℝ] V)} {d : Loss.System J T W}
    {σ : ℂ →L[ℝ] d.row 0}
variable {u v : d.Parameters} {r : Probe d σ} {z : d.row 0}

noncomputable def signal (r : Probe d σ) (u : d.Parameters) (v : d.row 0) :=
  probe r (d.graph u v.val - v.val)

theorem signal_apply (r : Probe d σ) (u : d.Parameters) (v : d.row 0) :
    signal r u v = form r (component d r.1 (d.graph u) v) := by
  change form r (proj d r.1.val (d.graph u v.val - v.val)) = _
  rw [map_sub,off d (d.index.mp r.1.property).1.symm,sub_zero]
  rfl

theorem signal_zero (r : Probe d σ) (v : d.row 0) : signal r 0 v = 0 := by
  have t : d.graph 0 v.val = v.val := by
    rw [Loss.System.graph,map_zero,NormedSpace.exp_zero,one_mul]
    exact Submodule.starProjection_eq_self_iff.mpr v.property
  rw [signal,t,sub_self,map_zero]

theorem signal_lower (r : Probe d σ) (u v : d.Parameters)
    (a : ∀ b : d.indices, d.height b.val < d.height r.1.val → u b = v b) :
    signal r u (σ I) - I • signal r u (σ 1) =
      signal r v (σ I) - I • signal r v (σ 1) := by
  simp only [signal_apply,row,LinearMap.add_apply,map_add,form_compatible,
    d.remainder_agree r.1 a,smul_add]
  abel

theorem signal_recover (q : Projection.Pair σ) (b : ∀ s, Projection.Scaled (parameter d s))
    {n : ℕ} (a : ∀ r : Probe d σ, order r < n → signal r u (σ 1) = signal r v (σ 1)) :
    ∀ s : d.indices, (slot d s).card < n → u s = v s := by
  refine d.by_height fun s ih c => ?_
  have h := d.remainder_agree s (v := u) (w := v) (fun t l => ih t l ((slot_mono d l).trans c))
  have p : component d s (d.graph u) (σ 1) = component d s (d.graph v) (σ 1) := by
    refine form_separates q (b s) fun k => ?_
    simpa only [signal_apply] using a ⟨s,k⟩ c
  rw [row,row,LinearMap.add_apply,LinearMap.add_apply,h,_root_.add_left_inj] at p
  apply sub_eq_zero.mp
  apply (b s).cancel (x := σ 1) (norm_pos_iff.mp (by rw [q.first];exact zero_lt_one))
  rw [map_sub,LinearMap.sub_apply,p,sub_self]

end QINilpotent.PaperII.Short
