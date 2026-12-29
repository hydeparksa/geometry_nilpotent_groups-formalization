module

public import QINilpotent.PaperII.Two.Distance
public import QINilpotent.PaperII.Two.Test

/-! The bounds on a block and its inverse give common bounds on the
two non-zero entries, also when the generators have different norms. -/
@[expose] public section
namespace QINilpotent.PaperII.Two
open Module Set Bigrading Character
open scoped ContDiff

open Energy Variation
variable {ι : Type*} [Fintype ι] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {a : V ≃ₗ[ℝ] V} {s t : ℝ} {x y : V}
    {m M : ℝ}

def Monomial (a : V ≃ₗ[ℝ] V) (x y : V) : Prop :=
  ∃ s t : ℝ, (a x = s • x ∧ a y = t • y) ∨ (a x = s • y ∧ a y = t • x)

private theorem entry (hy : y ≠ 0) (h : ‖operator a‖ ≤ m) (q : a x = s • y) :
    |s| ≤ m * ‖x‖ / ‖y‖ := by
  apply (le_div_iff₀ (norm_pos_iff.mpr hy)).mpr
  rw [← Real.norm_eq_abs,← norm_smul,← q]
  exact ((operator a).le_opNorm x).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

private theorem both (hx : x ≠ 0) (hy : y ≠ 0) (h : InBounds m a) (q : a x = s • y)
    (p : 0 < M) (l : m * ‖x‖ / ‖y‖ ≤ M) (r : m * ‖y‖ / ‖x‖ ≤ M) :
    M⁻¹ ≤ |s| ∧ |s| ≤ M := by
  have n := Character.scaled_ne hx q
  refine ⟨(inv_le_comm₀ p (abs_pos.mpr n)).mpr ?_,(entry hy h.1 q).trans l⟩
  have t : a.symm y = s⁻¹ • x := by
    rw [LinearEquiv.symm_apply_eq,map_smul,q,inv_smul_smul₀ n]
  rw [← abs_inv]
  exact (entry hx h.2 t).trans r

theorem bounds (hx : x ≠ 0) (hy : y ≠ 0) (m : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ ⦃a : V ≃ₗ[ℝ] V⦄, InBounds m a → ∀ ⦃s t : ℝ⦄,
      ((a x = s • x ∧ a y = t • y) ∨ (a x = s • y ∧ a y = t • x)) →
      (M⁻¹ ≤ |s| ∧ |s| ≤ M) ∧ (M⁻¹ ≤ |t| ∧ |t| ≤ M) := by
  let R (x y : V) := m * ‖x‖ / ‖y‖
  let M := max 1 (max (max (R x x) (R y y)) (max (R x y) (R y x)))
  have p : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
  have l : R x x ≤ M := by unfold M; simp
  have r : R y y ≤ M := by unfold M; simp
  have u : R x y ≤ M := by unfold M; simp
  have v : R y x ≤ M := by unfold M; simp
  refine ⟨M,p,?_⟩
  rintro a h s t (⟨k,g⟩|⟨k,g⟩)
  · exact ⟨both hx hx h k p l l,both hy hy h g p r r⟩
  exact ⟨both hx hy h k p u v,both hy hx h g p v u⟩

end QINilpotent.PaperII.Two
