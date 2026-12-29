module

public import QINilpotent.PaperI.AuditAngular.Strip

/-! The displacement has a uniform Hölder bound between any two points in the plane, including points lying in different strips. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Strips
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open Heis Real
open Threshold (radius)
open Threshold.Strips (Law)
open scoped RealInnerProductSpace ENNReal Pointwise

open Contact Paths
variable {a ε : ℝ} {P : Pattern}

theorem phase_change (A : Tile Waves.strip) (g h : H) :
    ‖A.phase g - A.phase h‖ = ‖plane g - plane h‖ / A.R := by
  have v (g) : A.phase g - A.phase 1 = A.R⁻¹ • plane g := by
    ext <;> simp [Tile.phase,Recipe.phase,Waves.strip,Tile.chart,Tile.edge,plane]
  rw [← sub_sub_sub_cancel_right (A.phase g) (A.phase h) (A.phase 1),
    v,v,← smul_sub,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr A.pos.le),div_eq_inv_mul]

theorem Pattern.Times.plane_bound (T : P.Times ε a) :
    ∃ B : ℝ, 0 < B ∧ ∀ g h : H, ∀ o : P.L.Ω, ∀ r : ℝ, 0 < r →
      ‖plane g - plane h‖ ≤ r →
      ‖plane ((P.tiling o).increment g) - plane ((P.tiling o).increment h)‖ ≤ B * r^(1-a) := by
  obtain ⟨K,hK,b⟩ := modulus
  have he := T.positive
  refine ⟨2*(K*ε),by positivity,fun g h o r hr gh => ?_⟩
  let p := P.tiling o
  have bound (u : H) : ‖plane ((p.tile u).increment g) - plane ((p.tile u).increment h)‖ ≤
      K*ε*r^(1-a) := by
    let A := p.tile u
    have ht : A.t = ε * A.R ^ (-a) := T.eq _
    have ht' : 0 ≤ A.t := P.nonneg _
    rw [plane_inc,plane_inc,← smul_sub,← smul_sub,norm_smul,norm_smul,
      Real.norm_of_nonneg A.pos.le,Real.norm_of_nonneg ht']
    have hv := (phase_change A g h).le.trans (div_le_div_of_nonneg_right gh A.pos.le)
    have h' := (b _ A.small (A.phase g) (A.phase h)).trans
      (mul_le_mul_of_nonneg_left (min_le_min_left _ hv) hK.le)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h' ht') A.pos.le).trans ?_
    have hi := mul_le_mul_of_nonneg_left (interpolation hr A.pos T.lo
      (by linarith [T.hi])) (mul_nonneg hK.le he.le)
    change A.R * (A.t * _) ≤ _
    rw [ht]
    exact (le_of_eq (by ring)).trans hi
  change ‖plane ((p.tile g).increment g) - plane ((p.tile h).increment h)‖ ≤ _
  by_cases hu : p.tile g = p.tile h
  · rw [hu]
    exact (bound h).trans (by nlinarith [show 0 ≤ K*ε*r^(1-a) by positivity])
  have hg := bound g
  have hh := bound h
  rw [outside _ _ _ (Ne.symm hu),sub_zero] at hg
  rw [outside _ _ _ hu,zero_sub,norm_neg] at hh
  exact (norm_sub_le _ _).trans (by linarith)

theorem Pattern.Times.pointwise (T : P.Times ε a) :
    ∃ K : ℝ, 0 < K ∧ ∀ r : ℝ, 0 < r → ∀ g, length e g ≤ r → ∀ o,
      ‖Threshold.error O e P.family.F P.family.θ g o‖ ≤ K*r^(1-a) := by
  obtain ⟨B,hB,b⟩ := T.plane_bound
  refine ⟨B,hB,fun r hr g hg o => ?_⟩
  rw [P.error]
  apply b g 1 o r hr
  rw [show plane (1 : H) = 0 from rfl,sub_zero,Prod.norm_def]
  exact (max_le (by simpa [plane] using (Heis.horizontal g).1)
    (by simpa [plane] using (Heis.horizontal g).2)).trans hg

end QINilpotent.PaperI.Examples.Strips
