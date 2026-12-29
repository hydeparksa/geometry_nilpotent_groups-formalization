module

public import QINilpotent.PaperII.Binary.String

/-! The opposite highest space is a line. Its non-vanishing endpoint map has even degree in dimension at least two. -/
@[expose] public section
namespace QINilpotent.PaperII.RankOne
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul Cut LastLowering WallVolume
open scoped Submodule

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Y Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}

namespace Data
variable (d : Data M D α U) (h : Summit M D μ x)
variable {m q j i : ℕ}

include h

theorem end_nonzero (e : μ (coroot α) = q) (m : u ≠ 0) : d.rung x u q ≠ 0 := by
  have n := norm_pos_iff.mpr m
  have p : ‖‖u‖⁻¹ • u‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ n.ne']
  intro z
  exact (d.rung_end h e p).1 (by rw [rung_smul,z,smul_zero])

theorem end_line (e : μ (coroot α) = q) (u : U) : d.rung x u q ∈ hSpace T (mirror α μ) := by
  rw [mirror,e]
  exact d.rung_weight h u q

include d in
theorem mark_even [FiniteDimensional ℝ U] (e : μ (coroot α) = q) (p : 1 < finrank ℝ U) :
    Even q := by
  by_contra! o
  obtain ⟨u,n⟩ := d.parameter
  have m : u ≠ 0 := by intro z; simp [z] at n
  let f (v : U) := ⟪d.rung x u q,d.rung x v q⟫
  have c : Continuous f := continuous_const.inner
    ((d.lower.continuous_of_finiteDimensional.pow q).clm_apply continuous_const)
  have a : 0 < f u := real_inner_self_pos.mpr (d.end_nonzero h e m)
  have b : f (-u) ≤ 0 := by
    change ⟪d.rung x u q,d.rung x (-u) q⟫ ≤ 0
    have z : d.rung x (-u) q = -d.rung x u q := by
      rw [rung,rung,map_neg,o.neg_pow,_root_.neg_apply]
    rw [z,inner_neg_right,neg_nonpos]
    exact a.le
  have conn := isConnected_compl_singleton_of_one_lt_rank (one_lt_rank_of_one_lt_finrank p) (0 : U)
  obtain ⟨v,t,l⟩ := conn.isPreconnected.intermediate_value
    (show -u ∈ ({0} : Set U)ᶜ from neg_ne_zero.mpr m) (show u ∈ ({0} : Set U)ᶜ from m)
    c.continuousOn ⟨b,a.le⟩
  have z := Span.line_eq (d.end_line h e u) (d.end_nonzero h e m)
    ((mirror_size d.toChamber d.pos μ).trans h.line)
  have k := d.end_line h e v
  rw [z] at k
  obtain ⟨r,w⟩ := Submodule.mem_span_singleton.mp k
  unfold f at l
  rw [← w,real_inner_smul_right] at l
  have r₀ := (mul_eq_zero.mp l).resolve_right a.ne'
  exact d.end_nonzero h e t (by rw [← w,r₀,zero_smul])

end Data

end QINilpotent.PaperII.RankOne
