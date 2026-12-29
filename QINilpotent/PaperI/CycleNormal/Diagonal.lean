module

public import QINilpotent.PaperI.LiftMain.Conclusion

/-! The scalar normal form, expressed on lifts in the attained ideal. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

variable {H : Type*} [LieRing H] [LieAlgebra ℝ H] {N : LieIdeal ℝ H}
    {U : Type*} [AddCommGroup U] [Module ℝ U] {V : Piece N (second N) U}
    {f : Dual ℝ H} {n : ℕ}

structure Diagonal (V : Piece N (second N) U) (f : Dual ℝ H) (n : ℕ) where
  x : Fin n → Dual ℝ U
  y : Fin n → Dual ℝ U
  u : Fin n → U
  dual : ∀ i j, x i (u j) = if i = j then 1 else 0
  expand : ∀ a ∈ N, ∀ b ∈ N, ∀ c ∈ N, f ⁅a,⁅b,c⁆⁆ =
    ∑ i, x i (V.p a) * (x i (V.p b) * y i (V.p c) - x i (V.p c) * y i (V.p b))

namespace Diagonal
variable (D : Diagonal V f n)

noncomputable def row (i : Fin n) : Dual ℝ H := f.comp (bracket H (V.s (D.u i)))

theorem row_eval (i : Fin n) {a b : H} (ha : a ∈ N) (hb : b ∈ N) :
    D.row i ⁅a,b⁆ = D.x i (V.p a) * D.y i (V.p b) - D.x i (V.p b) * D.y i (V.p a) := by
  rw [row,LinearMap.comp_apply,bracket_apply,D.expand _ (V.mem _) _ ha _ hb,V.inv]
  simp [D.dual]

theorem decompose (v : U) {a b : H} (ha : a ∈ N) (hb : b ∈ N) :
    f ⁅V.s v,⁅a,b⁆⁆ = ∑ i, D.x i v * D.row i ⁅a,b⁆ := by
  rw [D.expand _ (V.mem _) _ ha _ hb,V.inv]
  simp only [D.row_eval _ ha hb]

end Diagonal

end QINilpotent.PaperI.Mark
