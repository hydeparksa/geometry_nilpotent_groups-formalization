module

public import QINilpotent.PaperI.FibreDegree.Conjugation

/-! The third component of a bounded increment reads out the second component against every first direction. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Filter Topology
open scoped NNReal ContDiff Pointwise

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    {D : Dilations G} {K J : ℝ≥0}
variable {L V : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {c : ℕ} (H : Stratified e D i c)
variable {N M : Type*} [Group N] [MetricSpace N] [IsTopologicalGroup N]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {d : ExpChart N M} {j : V →ₗ[ℝ] M} {D' : Dilations N} {m : ℕ}
    (T : Stratified d D' j m)
variable {π : G →* N} (h : Flow.Graded d j e i π LinearMap.id)
variable {F : G → N} (hf : LipschitzWith K F)
    (one : F 1 = 1) (left : ∀ a, π a = 1 → ∀ x, F (a*x) = F a * F x)
    [FiniteDimensional ℝ L] [FiniteDimensional ℝ M]
    [FiniteDimensional ℝ V]
    [IsIsometricSMul G G] [IsIsometricSMul N N]
    (hp : ∀ a, π a = 1 → T.horizontal.p (F a) = 0)
    (onto : Function.Surjective (T.horizontal.p ∘ F))
    (cubic : ∀ y ∈ stratum e i 2, π (e.exp y) = 1 → T.truncation.z (F (e.exp y)) = 0)

include H T h hf one left hp cubic

omit [IsIsometricSMul G G] [IsIsometricSMul N N] in
theorem read_second {x : G} (hx : π x = 1) (y : G) :
    T.truncation.z ((F y)⁻¹ * F (y*x)) =
      -T.truncation.w (F x) (T.horizontal.p (F y)) := by
  have hc : π (y*x*y⁻¹) = 1 := by rw [map_mul,map_mul,hx,map_inv,mul_one,mul_inv_cancel]
  have he := left _ hc y
  rw [inv_mul_cancel_right] at he
  rw [he,← mul_assoc,(T.truncation.conjugate (hp _ hc) (F y)).2,
    cubic_vanish H T h hf one left cubic hc,zero_sub,second_fixed H T h hf one left hx]

include onto in
theorem second_vanish {x : G} (hx : π x = 1) : T.truncation.w (F x) = 0 := by
  obtain ⟨B,hB⟩ := layer_bound T 2
  let C := (B:ℝ) * (K * dist x 1)^3
  have bound (v : V) : ‖T.truncation.w (F x) v‖ ≤ C := by
    obtain ⟨y,rfl⟩ := onto v
    have hh := hf.dist_le_mul (y*x) y
    have hd : dist ((F y)⁻¹ * F (y*x)) 1 ≤ K * dist x 1 := by
      rw [← dist_mul_left (F y),mul_inv_cancel_left,mul_one]
      simpa only [dist_mul_left,mul_one] using
        (hh.trans_eq (congrArg (fun r : ℝ => K*r)
          (show dist (y*x) y = dist x 1 by simpa only [mul_one] using dist_mul_left y x 1)))
    have hq : ‖T.truncation.z ((F y)⁻¹ * F (y*x))‖ ≤ C :=
      (hB _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hd _) B.coe_nonneg)
    rw [read_second H T h hf one left hp cubic hx,norm_neg] at hq
    exact hq
  ext v
  change T.truncation.w (F x) v = 0
  by_contra he
  have ht := norm_pos_iff.mpr he
  obtain ⟨r,hr⟩ := exists_gt (max 0 (C / ‖T.truncation.w (F x) v‖))
  have hc := (div_lt_iff₀ ht).mp ((le_max_right _ _).trans_lt hr)
  have hh := bound (r • v)
  rw [map_smul,norm_smul,Real.norm_of_nonneg ((le_max_left _ _).trans hr.le)] at hh
  exact hc.not_ge hh

end QINilpotent.PaperI.Geometry
