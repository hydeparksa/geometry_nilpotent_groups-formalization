module

public import QINilpotent.Common.LocalScale.Expansion

/-! In a small ball every skew bound improves by the factor 2(2/3)². Iteration there gives a closed coframe. -/
@[expose] public section
namespace QINilpotent.LocalScale
open Module Set Filter Topology Metric
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {K : E → E →L[ℝ] E}

theorem skew_bound {z : E} (x y : E) :
    ‖skew K z x y‖ ≤ 2 * ‖fderiv ℝ K z‖ * ‖x‖ * ‖y‖ := by
  unfold skew
  refine (norm_sub_le _ _).trans ?_
  linarith only [(fderiv ℝ K z).le_opNorm₂ x y,(fderiv ℝ K z).le_opNorm₂ y x]

theorem skew_improve {z : E} {C : ℝ} (pos : 0 ≤ C)
    (act : ∀ u v, skew K (f z) (fderiv ℝ f z u) (fderiv ℝ f z v) =
      (2:ℝ) • skew K z u v)
    (inv : ∀ x, ∃ u, fderiv ℝ f z u = x ∧ ‖u‖ ≤ 2/3 * ‖x‖)
    (h : ∀ u v, ‖skew K z u v‖ ≤ C * ‖u‖ * ‖v‖) (x y : E) :
    ‖skew K (f z) x y‖ ≤ 8/9 * C * ‖x‖ * ‖y‖ := by
  obtain ⟨u,rfl,hu⟩ := inv x
  obtain ⟨v,rfl,hv⟩ := inv y
  rw [act,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  calc
    _ ≤ 2 * (C * ‖u‖ * ‖v‖) := by gcongr; exact h u v
    _ ≤ 2 * (C * (2/3 * ‖fderiv ℝ f z u‖) * (2/3 * ‖fderiv ℝ f z v‖)) := by gcongr
    _ = _ := by ring

variable [FiniteDimensional ℝ E]

theorem closed (f0 : f 0 = 0) (sm : ContDiffAt ℝ ∞ f 0)
    (df : HasFDerivAt f ((2 : ℝ) • ContinuousLinearMap.id ℝ E) 0)
    (reg : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ K z)
    (scale : ∀ᶠ z in 𝓝 0, (K (f z)).comp (fderiv ℝ f z) = (2:ℝ) • K z) :
    ∀ᶠ z in 𝓝 0, ∀ x y, fderiv ℝ K z x y = fderiv ℝ K z y x := by
  let C := ‖fderiv ℝ K 0‖ + 1
  have pos : 0 < C := by unfold C; positivity
  have b : ∀ᶠ z in 𝓝 0, ‖fderiv ℝ K z‖ < C :=
    ((reg.self_of_nhds.continuousAt_fderiv (by simp)).norm.tendsto).eventually
      (gt_mem_nhds (lt_add_one _))
  obtain ⟨r,hr,h⟩ := eventually_nhds_iff_ball.mp
    (b.and (preimage f0 sm df (eventually_skew f0 sm reg scale)))
  have hb (n : ℕ) : ∀ z ∈ ball (0:E) r, ∀ x y, ‖skew K z x y‖ ≤
      (8/9 : ℝ)^n * (2*C) * ‖x‖ * ‖y‖ := by
    induction n with
    | zero =>
      intro z hz x y
      rw [pow_zero,one_mul]
      exact (skew_bound x y).trans (by gcongr; exact (h z hz).1.le)
    | succ n ih =>
      intro y hy
      obtain ⟨z,rfl,hz,act,inv⟩ := (h y hy).2
      have m : z ∈ ball (0:E) r := by
        rw [mem_ball_zero_iff] at hy ⊢
        exact hz.trans_lt hy
      rw [pow_succ',mul_assoc]
      exact skew_improve (by positivity) act inv (ih z m)
  refine eventually_nhds_iff_ball.mpr ⟨r,hr,fun z hz x y => sub_eq_zero.mp ?_⟩
  apply norm_le_zero_iff.mp
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 8/9) (by norm_num)
  have lim' := ((lim.mul_const (2*C)).mul_const ‖x‖).mul_const ‖y‖
  simp only [zero_mul] at lim'
  exact ge_of_tendsto lim' (Eventually.of_forall fun n => hb n z hz x y)

end QINilpotent.LocalScale
