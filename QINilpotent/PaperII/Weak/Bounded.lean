module

public import QINilpotent.PaperII.Weak.Integration

/-! A bounded function of one variable with a vanishing higher
derivative is constant. We use this induction on test pairings, where
boundedness passes to every derivative by changing the test. -/
@[expose] public section
namespace QINilpotent.PaperII.Weak
open Module FiniteType

theorem affine_line {f : ℝ → ℂ} {a : ℂ} (h : ∀ s, HasDerivAt f a s) (t : ℝ) :
    f t - f 0 = t • a := by
  have hd (s : ℝ) : HasDerivAt (fun r : ℝ => f r - r • a) 0 s := by
    simpa only [one_smul,sub_self] using! (h s).sub ((hasDerivAt_id' s).smul_const a)
  have eq := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  rw [zero_smul,sub_zero] at eq
  exact sub_eq_iff_eq_add'.mpr (sub_eq_iff_eq_add.mp eq)

theorem bounded_line {f : ℝ → ℂ} {a : ℂ} (h : ∀ s, HasDerivAt f a s)
    (b : ∃ C : ℝ, ∀ s, ‖f s‖ ≤ C) (t : ℝ) : f t = f 0 := by
  obtain ⟨C,hC⟩ := b
  have za : a = 0 := by
    by_contra hn
    obtain ⟨r,hr⟩ := exists_gt ((C + ‖f 0‖) / ‖a‖)
    have gt := (div_lt_iff₀ (norm_pos_iff.mpr hn)).mp hr
    have le := (norm_sub_le (f r) (f 0)).trans (add_le_add_left (hC r) _)
    rw [affine_line h,norm_smul] at le
    exact gt.not_ge ((mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)).trans le)
  exact sub_eq_zero.mp (by rw [affine_line h,za,smul_zero])

variable {G L : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}

/-- A test pairing differentiates along this flow. -/
def moves (law : smoothLaw e) (v : L) (F : Functional e Set.univ) : Prop :=
  ∀ φ t, HasDerivAt (fun s => F (shift law v s φ))
    (weakField law Set.univ v F (shift law v t φ)) t

def boundedOrbit (law : smoothLaw e) (v : L) (F : Functional e Set.univ) : Prop :=
  ∀ φ, ∃ C : ℝ, ∀ t, ‖F (shift law v t φ)‖ ≤ C

variable {law : smoothLaw e} {v : L} {F : Functional e Set.univ}

theorem moves.field (h : moves law v F) : moves law v (weakField law Set.univ v F) := by
  intro φ t
  simpa only [weakField_apply,shift_commute] using! (h (testField law Set.univ v φ) t).neg

theorem boundedOrbit.field (h : boundedOrbit law v F) :
    boundedOrbit law v (weakField law Set.univ v F) := by
  intro φ
  simpa only [weakField_apply,shift_commute,norm_neg] using h (testField law Set.univ v φ)

theorem moves.constant (h : moves law v F) (b : boundedOrbit law v F) {m : ℕ}
    (zero : (weakField law Set.univ v ^ m) F = 0) :
    ∀ φ t, F (shift law v t φ) = F φ := by
  induction m generalizing F with
  | zero =>
    rw [pow_zero,one_apply_eq_self] at zero
    simp [zero]
  | succ m ih =>
    rw [pow_succ,mul_apply_eq_comp] at zero
    have const := ih h.field b.field zero
    intro φ t
    have hd := h φ
    simp only [const] at hd
    simpa only [shift_zero] using bounded_line hd (b φ) t

theorem moves.increment (h : moves law v F)
    (b : boundedOrbit law v (weakField law Set.univ v F)) {m : ℕ}
    (zero : (weakField law Set.univ v ^ m) (weakField law Set.univ v F) = 0)
    (φ : Test e Set.univ) :
    F (shift law v 1 φ) - F φ = weakField law Set.univ v F φ := by
  have hd := h φ
  simp only [h.field.constant b zero] at hd
  simpa only [shift_zero,one_smul] using affine_line hd 1

end QINilpotent.PaperII.Weak
