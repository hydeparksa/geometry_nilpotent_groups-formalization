module

public import QINilpotent.PaperII.Shared.Translation

/-! Paper II §2, red:shift. On a homogeneous input line the parameter
of an additive output scales with the input degree. The metric bound
at all scales forces any surviving output to have that same degree. -/
@[expose] public section
namespace QINilpotent.PaperII
open Metric NNReal Filter Topology

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem real_parameter {f : ℝ → W} (hc : Continuous f)
    (ha : ∀ s t, f (s+t) = f s + f t) (r : ℝ) : f r = r • f 1 := by
  let A : ℝ →+ W := {
    toFun := f
    map_zero' := by
      have h := ha 0 0
      rw [zero_add] at h
      exact (add_left_cancel (show f 0 + 0 = f 0 + f 0 by rw [add_zero]; exact h)).symm
    map_add' := ha }
  simpa only [smul_eq_mul, mul_one] using! (map_real_smul A hc r (1 : ℝ))

theorem weight_bound {j k : ℕ} {a C : ℝ} (ha : 0 < a)
    (h : ∀ r : ℝ, 0 < r → r^j * a ≤ r^k * C) : j = k := by
  obtain ⟨r,hr⟩ := exists_gt (max (1 : ℝ) (C/a))
  have ge := (le_max_left _ _).trans hr.le
  have pos : 0 < r := zero_lt_one.trans_le ge
  have gt := (div_lt_iff₀ ha).mp ((le_max_right _ _).trans_lt hr)
  apply le_antisymm
  · by_contra! hkj
    have le := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ge (Nat.succ_le_of_lt hkj))
      ha.le).trans (h r pos)
    rw [pow_succ, mul_assoc, mul_le_mul_iff_right₀ (by positivity : 0 < r^k)] at le
    exact gt.not_ge le
  · by_contra! hjk
    have le := h r⁻¹ (by positivity)
    rw [inv_pow, inv_pow, inv_mul_le_iff₀ (by positivity), mul_left_comm,
      le_inv_mul_iff₀ (by positivity)] at le
    have b := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ge (Nat.succ_le_of_lt hjk))
      ha.le).trans le
    rw [pow_succ, mul_assoc, mul_le_mul_iff_right₀ (by positivity : 0 < r^j)] at b
    exact gt.not_ge b

variable {G : Type*} [Group G] [MetricSpace G] {D : Dilations G}

/-- A one-parameter subgroup of degree j. -/
structure Homogeneous (D : Dilations G) (j : ℕ) (b : ℝ → G) : Prop where
  cont : Continuous b
  add : ∀ s t, b (s+t) = b s * b t
  scale : ∀ r : ℝ, 0 < r → ∀ t, D.δ r (b t) = b (r^j * t)

variable {j k : ℕ} {b : ℝ → G}

theorem Homogeneous.power (h : Homogeneous D j b) (t : ℝ) : powerScale D j (b t) := by
  have hp (n : ℕ) : b ((n : ℝ)*t) = b t ^ n := by
    induction n with
    | zero =>
      have q := h.add 0 0
      simp only [zero_add] at q
      simp only [Nat.cast_zero,zero_mul,pow_zero]
      exact mul_left_cancel (show b 0 * b 0 = b 0 * 1 by rw [mul_one]; exact q.symm)
    | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,h.add,ih,pow_succ]
  intro n hn
  rw [h.scale _ (by positivity), ← hp, Nat.cast_pow]

def increment (F : G → G) (x u : G) := (F x)⁻¹ * F (x*u)

variable [IsIsometricSMul G G] [LocallyCompactSpace G] {K : ℝ≥0}
    {F : G → G} {x : G}

theorem scale_increment (hf : LipschitzWith K F) (hb : Homogeneous D j b)
    {f : G → W} (hc : Continuous f)
    (hs : ∀ r : ℝ, 0 < r → ∀ y, f (D.δ r y) = (r^k) • f y)
    (ha : ∀ t, f (increment F x (b t)) = t • f (increment F x (b 1)))
    (r : ℝ) (hr : 0 < r) :
    f (increment F x (D.δ r (b 1))) = (r^k) • f (increment F x (b 1)) := by
  let w := f (increment F x (b 1))
  have eq (s : ℝ) (hp : 0 < s) : f (increment F x (D.δ s (b 1))) = (s^j) • w := by
    rw [hb.scale s hp,mul_one,ha]
  rw [eq r hr]
  by_cases hw : w = 0
  · change (r^j) • w = (r^k) • w
    rw [hw,smul_zero,smul_zero]
  obtain ⟨C,hC⟩ := (compact_ball_one D ((K : ℝ) * dist (b 1) 1)).exists_bound_of_continuousOn
    hc.continuousOn
  suffices j = k by rw [this]
  apply weight_bound (C := C) (norm_pos_iff.mpr hw)
  intro s hp
  let y := rescale D F x s (b 1)
  have bd := (rescale_lip D hf x hp).dist_le_mul (b 1) 1
  rw [rescale_one] at bd
  have mem : y ∈ closedBall 1 ((K : ℝ) * dist (b 1) 1) := mem_closedBall.mpr bd
  have same := hs s hp y
  unfold y rescale at same
  rw [MulEquiv.apply_symm_apply] at same
  have id : (s^j) • w = (s^k) • f y := (eq s hp).symm.trans same
  have n := congrArg norm id
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)] at n
  exact n.le.trans (mul_le_mul_of_nonneg_left (hC y mem) (by positivity))

omit [LocallyCompactSpace G] [IsIsometricSMul G G] in
theorem identify_increment {A : G → G} (hl : limitAt D F x A)
    {f : G → W} (hc : Continuous f)
    (hs : ∀ r : ℝ, 0 < r → ∀ y, f (D.δ r y) = (r^k) • f y) (u : G)
    (he : ∀ r : ℝ, 0 < r → f (increment F x (D.δ r u)) = (r^k) • f (increment F x u)) :
    f (increment F x u) = f (A u) := by
  refine tendsto_nhds_unique tendsto_const_nhds (((hc.tendsto _).comp (hl u)).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hp : 0 < r := hr
  have eq := hs r hp (rescale D F x r u)
  unfold rescale at eq
  rw [MulEquiv.apply_symm_apply] at eq
  exact smul_right_injective W (pow_ne_zero k hp.ne') (eq.symm.trans (he r hp))

end QINilpotent.PaperII
