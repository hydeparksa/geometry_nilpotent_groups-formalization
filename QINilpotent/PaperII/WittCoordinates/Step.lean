module

public import QINilpotent.PaperII.WittCoordinates.Roots

/-! Adding a new first coordinate. Its difference with the previous first coordinate gives the new long simple root. -/
@[expose] public section
namespace QINilpotent.PaperII.Witt
open Module Set LieAlgebra
open Matrix Serre OrthogonalModel
open scoped RealInnerProductSpace

variable {J V : Type*} [DecidableEq J] {d : Pattern J}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {e f g : V}
namespace Roots
variable (c : Roots d e)

theorem difference (u : ‖f‖ = 1) (p : ∀ i, ⟪f,c.α i⟫ = 0) : ‖f-e‖ ^ 2 = 2 := by
  rw [norm_sub_sq_real,u,c.unit,c.perpendicular p c.span]
  norm_num

def step (u : ‖f‖ = 1) (p : ∀ i, ⟪f,c.α i⟫ = 0) : Roots d.larger f where
  α := c.next f
  unit := u
  independent := c.next_independent u p
  span := c.next_span f
  cartan := by
    rintro (_|i) (_|j)
    · rw [real_inner_self_eq_norm_sq,Datum.entry,ite_eq_left rfl,Int.cast_ofNat,mul_comm]
    · rw [d.larger_row,Int.cast_neg,Int.cast_natCast]
      change 2 * ⟪f-e,c.α j⟫ = ‖f-e‖^2 * _
      rw [inner_sub_left,p,real_inner_comm (c.α j) e,c.first,c.difference u p]
      ring
    · rw [d.larger_column,Int.cast_neg,Int.cast_natCast]
      change 2 * ⟪c.α i,f-e⟫ = ‖c.α i‖^2 * _
      rw [inner_sub_right,real_inner_comm f,p,zero_sub,mul_neg,c.label,mul_neg]
    rw [d.larger_old]
    exact c.cartan i j
  first := by
    rintro (_|i)
    · change ⟪f-e,f⟫ = ((1:ℕ):ℝ)
      rw [inner_sub_left,real_inner_self_eq_norm_sq,real_inner_comm f,c.perpendicular p c.span,u]
      norm_num
    change ⟪c.α i,f⟫ = ((0:ℕ):ℝ)
    rw [real_inner_comm,p,Nat.cast_zero]
  label := by
    rintro (_|i)
    · change 2 * ⟪f-e,f⟫ = ‖f-e‖^2 * ((1:ℕ):ℝ)
      rw [inner_sub_left,real_inner_self_eq_norm_sq,real_inner_comm f,c.perpendicular p c.span,
        c.difference u p,u]
      norm_num
    change 2 * ⟪c.α i,f⟫ = _ * ((0:ℕ):ℝ)
    rw [real_inner_comm,p,Nat.cast_zero,mul_zero,mul_zero]

end Roots

end QINilpotent.PaperII.Witt
