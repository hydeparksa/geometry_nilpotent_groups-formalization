module

public import QINilpotent.PaperI.NetLift.Mesh

/-! The modulus of the projected paths on the unit interval gives an inverse polynomial modulus after normalisation. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c) [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
    [IsIsometricSMul G G]
variable {Ω E : Type*} [NormedAddCommGroup E] {u : Ω → E → ℝ → V}
    (ctrl : Controlled (fun z : Ω × Icc (0:ℝ) 1 => fun x => u z.1 x z.2.val))
    {d : ℕ} (speed : ∀ᶠ R : ℝ in atTop, ∀ ω x, ‖x‖ ≤ R → UnitArc H (R^d) (u ω x))

include H ctrl speed in
theorem scaled_change (k : ℕ) :
    ∃ m : ℕ, ∀ᶠ R : ℝ in atTop, ∀ ω x y, ‖x‖ ≤ R → ‖y‖ ≤ R → dist x y ≤ (R^m)⁻¹ →
      dist (e.exp.symm (scaledArc H (R^d) (u ω x) 1))
        (e.exp.symm (scaledArc H (R^d) (u ω y) 1)) ≤ (R^k)⁻¹ := by
  obtain ⟨B,hB,b⟩ := curve_compare H
  obtain ⟨m,hm⟩ := ctrl.change ((k+1)+(k+1))
  refine ⟨m,?_⟩
  filter_upwards [speed,hm,partition_mesh hB k,eventually_ge_atTop (1:ℝ)]
    with R hs hc hn hR ω x y hx hy hd
  obtain ⟨n,hn,le⟩ := hn
  have p := hs ω x hx
  have q := hs ω y hy
  refine le_trans (b p.lip q.lip p.zero q.zero ?_ n hn) le
  intro t ht
  have hp := zero_lt_one.trans_le hR
  rw [p.proj,q.proj,dist_smul₀,Real.norm_of_nonneg (by positivity),two_mul]
  refine (mul_le_of_le_one_left dist_nonneg
    (inv_le_one_of_one_le₀ (one_le_pow₀ hR))).trans ?_
  exact (dist_sub_sub_le _ _ _ _).trans (add_le_add
    (hc (ω,⟨t,ht⟩) x y hx hy hd) (hc (ω,⟨0,left_mem_Icc.mpr zero_le_one⟩) x y hx hy hd))

end QINilpotent.PaperI.Geometry
