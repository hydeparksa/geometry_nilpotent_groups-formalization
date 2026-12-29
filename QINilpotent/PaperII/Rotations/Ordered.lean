module

public import QINilpotent.PaperII.Rotations.Bracket

/-! For the last row one may take products in a fixed ordered
orthonormal basis. In the lift the diagonal coefficients vanish,
and reversing a pair changes its sign. -/
@[expose] public section
namespace QINilpotent.PaperII.Rotations
open Module
open scoped RealInnerProductSpace InnerProduct

variable {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    {A B : Module.End ℝ U} {u v w : U}
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]
    {a b z : Z} {L : Module.End ℝ Z}
variable (s : System U Z)

theorem frame_orthogonal (b : InnerProductSpace.Core ℝ U)
    {i j : Fin (finrank ℝ U)} (n : i ≠ j) :
    (frame b).dot ((frame b).e i) ((frame b).e j) = 0 := by
  let _ : InnerProductSpace.Core ℝ U := b
  let _ : NormedAddCommGroup U := InnerProductSpace.Core.toNormedAddCommGroup (cd:=b)
  let _ : InnerProductSpace ℝ U :=
    InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ U)
  exact (stdOrthonormalBasis ℝ U).orthonormal.2 n

def System.ordered : Submodule ℝ (Module.End ℝ U) :=
  Submodule.span ℝ {A | ∃ i j, i < j ∧ A = s.J (s.long.e i) * s.J (s.long.e j)}

variable (o : ∀ {i j}, i ≠ j → s.long.dot (s.long.e i) (s.long.e j) = 0)
include o

theorem System.ordered_mem {i j : Fin (finrank ℝ Z)} (n : i ≠ j) :
    s.J (s.long.e i) * s.J (s.long.e j) ∈ s.ordered := by
  rcases n.lt_or_gt with h|h
  · exact Submodule.subset_span ⟨i,j,h,rfl⟩
  have t := s.anti (s.long.e i) (s.long.e j)
  rw [o n,mul_zero,neg_zero,zero_smul,add_eq_zero_iff_eq_neg] at t
  rw [t]
  exact s.ordered.neg_mem (Submodule.subset_span ⟨j,i,h,rfl⟩)

theorem System.lift_ordered (l : L ∈ s.long.skew) : s.lift L ∈ s.ordered := by
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro i _
  rw [← s.long.total (L (s.long.e i)),map_sum,Finset.mul_sum]
  apply Submodule.sum_mem
  intro j _
  by_cases n : i = j
  · subst j
    rw [s.long.perp l,zero_smul,map_zero,mul_zero]
    exact s.ordered.zero_mem
  rw [map_smul,mul_smul_comm]
  exact s.ordered.smul_mem _ (s.ordered_mem o n)

theorem System.ordered_eq (k : s.central = ⊥) : s.normaliser = s.ordered := by
  apply le_antisymm
  · rintro A ⟨L,h⟩
    rw [h.eq_lift k]
    exact s.lift_ordered o h.long
  apply Submodule.span_le.mpr
  rintro _ ⟨i,j,h,rfl⟩
  exact ⟨_,s.product_action (o h.ne)⟩

end QINilpotent.PaperII.Rotations
