module

public import QINilpotent.PaperII.Shared.NormalClosure

/-! Paper II §2, red:shift. The iteration argument only needs a growth
estimate at a fixed base point. We use powers n^j to avoid taking roots. -/
@[expose] public section
namespace QINilpotent.PaperII
open Metric NNReal

variable {G L V W : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : ExpChart G L} {D : Dilations G} (P : Horizontal e D V)
    {K J : ℝ≥0} {B : G ≃ G} {b : G} {j : ℕ}

theorem Horizontal.proj_lip [LocallyCompactSpace G] [IsIsometricSMul G G] :
    ∃ C : ℝ≥0, LipschitzWith C P.p := by
  obtain ⟨C,hC⟩ := (compact_ball_one D 1).exists_bound_of_continuousOn P.cont.continuousOn
  have pos := (norm_nonneg _).trans (hC 1 (mem_closedBall_self zero_le_one))
  refine ⟨⟨C,pos⟩, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  have bound (z : G) : ‖P.p z‖ ≤ C * dist z 1 := by
    by_cases hz : z = 1
    · simp [hz, P.one]
    have hp := dist_pos.mpr hz
    have hr := inv_pos.mpr hp
    have m : D.δ (dist z 1)⁻¹ z ∈ closedBall (1 : G) 1 := by
      have eq := D.scale hr z 1
      rw [map_one, inv_mul_cancel₀ hp.ne'] at eq
      exact mem_closedBall.mpr eq.le
    have h := hC _ m
    rw [P.scale hr, norm_smul, Real.norm_of_nonneg hr.le, inv_mul_le_iff₀ hp, mul_comm] at h
    exact h
  have h := bound (y⁻¹*x)
  rw [P.add, P.inv, add_comm, ← sub_eq_add_neg, ← dist_mul_left y (y⁻¹*x), mul_inv_cancel_left,
    mul_one] at h
  rw [dist_eq_norm]
  exact h

def shift (B : G ≃ G) (b x : G) : G := B (b * B.symm x)

def displacement (B : G ≃ G) (b x : G) : V := P.p (shift B b x) - P.p x

omit [MetricSpace G] in
theorem shift_respects {N : Subgroup G} [N.Normal]
    (hr : respects B N) (hb : b ∈ N) (x : G) : x⁻¹ * shift B b x ∈ N := by
  obtain ⟨y,rfl⟩ := B.surjective x
  have m : y⁻¹ * (b*y) ∈ N := by
    simpa [mul_assoc] using Subgroup.Normal.conj_mem b hb y⁻¹
  simpa [shift] using hr y (b*y) m

/-- A homogeneous exponential of degree j at integral dilation factors. -/
def powerScale (D : Dilations G) (j : ℕ) (b : G) : Prop :=
  ∀ n : ℕ, 0 < n → D.δ n b = b ^ (n^j)

theorem powerScale.of_exp {a : L}
    (h : ∀ r : ℝ, 0 < r → D.δ r (e.exp a) = e.exp ((r^j) • a)) :
    powerScale D j (e.exp a) := by
  intro n hn
  rw [h _ (by positivity), e.nat_pow, Nat.cast_pow]

theorem sublinear_vanish {w : W} {C : ℝ} (hj : 2 ≤ j)
    (bound : ∀ n : ℕ, 0 < n → ‖((n : ℝ) ^ j) • w‖ ≤ (n : ℝ) * C) : w = 0 := by
  by_contra hw
  have hp := norm_pos_iff.mpr hw
  obtain ⟨n,hn⟩ := exists_nat_gt (max 1 (C / ‖w‖))
  have ge := (le_max_left _ _).trans hn.le
  have pos : 0 < (n : ℝ) := zero_lt_one.trans_le ge
  have gt := (div_lt_iff₀ hp).mp ((le_max_right _ _).trans_lt hn)
  have bd := bound n (by exact_mod_cast pos)
  rw [norm_smul, Real.norm_of_nonneg (by positivity)] at bd
  apply (mul_lt_mul_of_pos_left gt pos).not_ge
  rw [← mul_assoc, ← sq]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ge hj) hp.le).trans bd

variable [IsIsometricSMul G G]

theorem powerScale.growth (hs : powerScale D j b) (y : G) (n : ℕ) (hn : 0 < n) :
    dist (b ^ (n^j) * y) y ≤ (n : ℝ) * (dist y 1 + dist b 1 + dist 1 y) := by
  have d := D.scale (show 0 < (n : ℝ) by positivity) b 1
  rw [hs n hn, map_one] at d
  have h := dist_triangle (b ^ (n^j) * y) (b ^ (n^j)) y
  have f : dist (b ^ (n^j) * y) (b ^ (n^j)) = dist y 1 := by
    simpa using dist_mul_left (b ^ (n^j)) y 1
  have ge : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [f] at h
  refine h.trans ((add_le_add_right (dist_triangle _ 1 _) _).trans ?_)
  rw [d, ← add_assoc, mul_add, mul_add]
  exact add_le_add (add_le_add (le_mul_of_one_le_left dist_nonneg ge) le_rfl)
    (le_mul_of_one_le_left dist_nonneg ge)

omit [IsIsometricSMul G G] in
theorem shift_sum {N : Subgroup G} [N.Normal] (hr : respects B N) (hb : b ∈ N)
    (A : V →L[ℝ] W) (ha : N ≤ periods (fun x => A (displacement P B b x)))
    (x : G) (m : ℕ) :
    A (displacement P B (b^m) x) = (m : ℝ) • A (displacement P B b x) := by
  induction m with
  | zero => simp [displacement,shift]
  | succ m ih =>
    let z := shift B (b^m) x
    have mem : x⁻¹ * z ∈ N := shift_respects hr (N.pow_mem hb m) x
    have per : A (displacement P B b z) = A (displacement P B b x) := by
      simpa only [mul_inv_cancel_left] using ha mem x
    have sum : displacement P B (b^(m+1)) x =
        displacement P B (b^m) x + displacement P B b z := by
      simp [displacement,z,shift,pow_succ',mul_assoc,sub_eq_add_neg,add_comm,add_assoc]
    rw [sum, map_add, ih, per, Nat.cast_succ, add_smul, one_smul]

variable [LocallyCompactSpace G]

theorem projection_zero {N : Subgroup G} [N.Normal] (hr : respects B N) (hb : b ∈ N)
    (hf : LipschitzWith K B) (hj : 2 ≤ j) (hs : powerScale D j b)
    (A : V →L[ℝ] W) (ha : N ≤ periods (fun x => A (displacement P B b x)))
    (x : G) : A (displacement P B b x) = 0 := by
  obtain ⟨C,hC⟩ := P.proj_lip
  let y := B.symm x
  let k := ‖A‖₊ * (C * K)
  have lip : LipschitzWith k (A ∘ P.p ∘ B) := A.lipschitzWith.comp (hC.comp hf)
  apply sublinear_vanish (C := (k : ℝ) * (dist y 1 + dist b 1 + dist 1 y)) hj
  intro n hn
  have eq := shift_sum P hr hb A ha x (n^j)
  rw [Nat.cast_pow] at eq
  rw [← eq, displacement, map_sub, ← dist_eq_norm, mul_left_comm (n : ℝ)]
  have bd := (lip.dist_le_mul (b ^ (n^j) * y) y).trans
    (mul_le_mul_of_nonneg_left (hs.growth y n hn) k.coe_nonneg)
  simpa only [Function.comp_apply,y,Equiv.apply_symm_apply,shift] using bd

end QINilpotent.PaperII
