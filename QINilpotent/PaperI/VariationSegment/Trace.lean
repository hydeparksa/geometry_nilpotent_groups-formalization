module

public import QINilpotent.PaperI.VariationSegment.Split

/-! The individual Lipschitz bound is separate from the uniform bounds for the velocity and the divided first displacements. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry.Variation
open Module Set
open PaperII Filter Topology Metric
open scoped NNReal ContDiff Pointwise

variable {G L V : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {D : Dilations G} {P : Horizontal e D V}
variable {γ : ℝ → G} {a : V} {s m t : ℝ} {S : Set ℝ} {u : ℝ → V} {ε K : ℝ}

structure Trace (P : Horizontal e D V) (a : V) (γ : ℝ → G) (u : ℝ → V) (ε : ℝ) : Prop where
  lip : ∃ J, LipschitzWith J γ
  first : ∀ s t : ℝ, P.p (γ t) - P.p (γ s) = (t-s) • a + ε • (u t - u s)

structure Control (S : Set ℝ) (K ε : ℝ) (a : V) (u : ℝ → V) : Prop where
  nonneg : 0 ≤ K
  pos : 0 < ε
  small : ε ≤ 1
  speed : ‖a‖ ≤ K
  holder : ∀ {s t : ℝ}, Short S s t → ‖u t - u s‖ ≤ K * scale s t

theorem Trace.first_seg (h : Trace P a γ u ε) (s t : ℝ) :
    P.p (segment P a γ s t) = ε • (u t - u s) := by
  rw [segment,P.add,P.add,P.inv,P.inv,step,Horizontal.lift,P.proj]
  rw [add_assoc,neg_add_eq_sub,neg_add_eq_sub,h.first]
  abel

theorem Trace.distance [IsIsometricSMul G G] [FiniteDimensional ℝ V]
    (h : Trace P a γ u ε) : ∃ B, ∀ s t, dist 1 (segment P a γ s t) ≤ B * dist s t := by
  obtain ⟨J,hJ⟩ := h.lip
  obtain ⟨A,hA⟩ := lift_bound P
  refine ⟨A*‖a‖ + J,fun s t => ?_⟩
  have d := dist_mul_left (γ s * step P a s t) 1 (segment P a γ s t)
  rw [mul_one,segment,← mul_inv_rev,mul_inv_cancel_left] at d
  rw [segment,← mul_inv_rev,← d,add_mul]
  refine (dist_triangle _ (γ s) _).trans (add_le_add ?_ (hJ.dist_le_mul _ _))
  have g := dist_mul_left (γ s) 1 (step P a s t)
  rw [mul_one] at g
  rw [dist_comm,g,step]
  refine (hA _).trans_eq ?_
  rw [norm_smul,← dist_eq_norm_sub,dist_comm]
  ring

end QINilpotent.PaperI.Geometry.Variation
