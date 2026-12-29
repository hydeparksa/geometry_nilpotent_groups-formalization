module

public import QINilpotent.Common.LocalOneParameter.Extend

/-! A differentiable germ commuting with doubling is linear near zero. Maps commuting with squaring are determined globally by their germs. -/
@[expose] public section
namespace QINilpotent.SmoothExp
open Module Set Filter Topology Metric
open scoped ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type*} [Group G] {f : E → G}

namespace Dyadic
variable {u : E → E} {A : E →L[ℝ] E}

theorem linear_germ (zero : u 0 = 0) (der : HasFDerivAt u A 0)
    (h : ∀ᶠ z in 𝓝 0, u ((2:ℝ) • z) = (2:ℝ) • u z) : ∀ᶠ z in 𝓝 0, u z = A z := by
  obtain ⟨r,hr,b⟩ := eventually_nhds_iff_ball.mp h
  refine eventually_nhds_iff_ball.mpr ⟨r,hr,fun z hz => ?_⟩
  have t (n : ℕ) : u (shrink n z) = shrink n (u z) := by
    induction n with
    | zero => rw [shrink_zero,shrink_zero]
    | succ n ih =>
      apply smul_right_injective E (by norm_num : (2:ℝ) ≠ 0)
      have k := stays (show shrink 0 z ∈ ball 0 r by rw [shrink_zero]; exact hz)
        (Nat.zero_le (n+1))
      dsimp only
      rw [← b _ k,twice,twice,ih]
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  have tl : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have lim := tl.mul_const ‖z‖
  rw [zero_mul] at lim
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨n,hn⟩ := ((tends z).eventually (der.isLittleO.def (show 0 < ε from hε))).exists
  rw [zero,sub_zero,sub_zero,t,shrink,shrink,map_smul,← smul_sub,
    norm_smul,norm_smul,mul_left_comm ε] at hn
  exact (mul_le_mul_iff_right₀ (norm_pos_iff.mpr (by positivity))).mp hn

theorem stage_eq (sq : ∀ z, f ((2:ℝ) • z) = f z * f z) (n : ℕ) (x : E) :
    stage f n x = f x := by
  induction n with
  | zero => rw [stage,shrink_zero,pow_zero,pow_one]
  | succ n ih =>
    have e := sq (shrink (n+1) x)
    rw [twice] at e
    rw [← ih,stage,stage,e,pow_succ',pow_mul,pow_two]

theorem unique {g : E → G} (sq : ∀ z, f ((2:ℝ) • z) = f z * f z)
    (sg : ∀ z, g ((2:ℝ) • z) = g z * g z) (eq : f =ᶠ[𝓝 0] g) : f = g := by
  funext x
  obtain ⟨n,hn⟩ := ((tends x).eventually eq).exists
  rw [← stage_eq sq n x,← stage_eq sg n x,stage,stage,hn]

end Dyadic

end QINilpotent.SmoothExp
