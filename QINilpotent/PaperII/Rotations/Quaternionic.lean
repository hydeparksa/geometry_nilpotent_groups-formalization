module

public import QINilpotent.PaperII.Rotations.Complex

/-! Long multiplicity three. The three Clifford generators
account for all rotations of the long space. The complementary
summand consists of the skew quaternion-linear maps. -/
@[expose] public section
namespace QINilpotent.PaperII.Rotations
open Module
open scoped RealInnerProductSpace InnerProduct

variable {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    {A B : Module.End ℝ U} {u v w : U}
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]
    {a b z : Z} {L : Module.End ℝ Z}
variable (s : System U Z)

theorem System.primitive_eq (r : finrank ℝ Z ≠ 1) : s.primitive = s.central := by
  refine le_antisymm inf_le_left (le_inf le_rfl ?_)
  intro A h
  exact LinearMap.mem_ker.mpr (s.central_orthogonal r h)

theorem System.quaternionic (c : s.compatible) (p : 0 < finrank ℝ U)
    (r : finrank ℝ Z = 3) (q : s.products ≤ LinearMap.range s.J) :
    s.image = s.normaliser ∧ s.image = s.central ⊔ LinearMap.range s.J := by
  have w : s.weight ≠ 0 := by
    rw [System.weight,r]
    norm_num
    positivity
  have l := sup_le s.primitive_le (s.generators_le w)
  rw [s.primitive_eq (by omega)] at l
  have m : s.normaliser ≤ s.central ⊔ LinearMap.range s.J := by
    rw [s.decompose]
    exact sup_le_sup_left q _
  have i := s.image_le c
  exact ⟨le_antisymm i (le_trans m l),le_antisymm (le_trans i m) l⟩

end QINilpotent.PaperII.Rotations
