module

public import QINilpotent.PaperI.ExampleStrips.Holder

/-! A strict power for the full horizontal error. In different strips we compare each packet to its zero extension at the opposite endpoint. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Strips
open Module Set Filter Topology
open Heis Contact Paths MeasureTheory Cuts Mark Real
open Threshold.Strips (Law)
open scoped RealInnerProductSpace ENNReal NNReal

theorem outside (p : Tiling Waves.strip) (g h : H) (ne : p.tile h ≠ p.tile g) :
    plane ((p.tile g).increment h) = 0 := by
  have he : (p.tile g).height h ∉ middle := by
    intro ht
    exact ne (p.same _ _ ⟨(Recipe.interior ht).1.le,(Recipe.interior ht).2⟩)
  rw [Tile.increment,Waves.strip.still (p.tile g).valid he,map_one]
  rfl

namespace Pattern
variable (P : Pattern)


theorem error (g : H) (ω : P.L.Ω) :
    Threshold.error O e P.family.F P.family.θ g ω =
      plane ((P.tiling ω).increment g) - plane ((P.tiling ω).increment 1) := by
  rw [Threshold.error,P.identity,P.increment,P.increment,P.L.one]
  change plane (P.based ω g) - plane g = _
  rw [P.based_eq]
  ext <;> simp [plane] <;> ring

variable {P} {a ε : ℝ} (T : P.Times ε a)

include T in
theorem Times.gain (ha : 0 < a) : Threshold.Contact.Strict P.family.F P.family.θ := by
  obtain ⟨K,hK,h⟩ := modulus
  have he := T.positive
  refine ⟨2*(K*ε),by positivity,1-a,by linarith [T.hi],by linarith,
    fun r hr g hg => ae_of_all _ fun ω => ?_⟩
  let p := P.tiling ω
  have bound (u : H) : ‖plane ((p.tile u).increment g) - plane ((p.tile u).increment 1)‖ ≤
      K*ε*r^(1-a) := by
    let A := p.tile u
    have hr' := zero_lt_one.trans_le hr
    have ht : A.t = ε * A.R ^ (-a) := T.eq _
    have ht' : 0 ≤ A.t := P.nonneg _
    rw [plane_inc,plane_inc,← smul_sub,← smul_sub,norm_smul,norm_smul,
      Real.norm_of_nonneg A.pos.le,Real.norm_of_nonneg ht']
    have hv := (phase_dist A g).trans (div_le_div_of_nonneg_right hg A.pos.le)
    have h' := (h _ A.small (A.phase g) (A.phase 1)).trans
      (mul_le_mul_of_nonneg_left (min_le_min_left _ hv) hK.le)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h' ht') A.pos.le).trans ?_
    have hi := mul_le_mul_of_nonneg_left (interpolation hr' A.pos T.lo
      (by linarith [T.hi])) (mul_nonneg hK.le he.le)
    change A.R * (A.t * _) ≤ _
    rw [ht]
    exact (le_of_eq (by ring)).trans hi
  rw [P.error]
  change ‖plane ((p.tile g).increment g) - plane ((p.tile 1).increment 1)‖ ≤ _
  by_cases hu : p.tile g = p.tile 1
  · rw [hu]
    exact (bound 1).trans (by have := zero_lt_one.trans_le hr; nlinarith
      [show 0 ≤ K*ε*r^(1-a) by positivity])
  have a₁ := bound g
  have a₂ := bound 1
  rw [outside _ _ _ (Ne.symm hu),sub_zero] at a₁
  rw [outside _ _ _ hu,zero_sub,norm_neg] at a₂
  exact (norm_sub_le _ _).trans (by linarith)

end Pattern

end QINilpotent.PaperI.Examples.Strips
