module

public import QINilpotent.PaperII.Rotations.System

/-! Paper II §12, mult:D. The last term is the Clifford action
of the vector dual to pairing with the generators. This description
makes self-adjointness transparent. -/
@[expose] public section
namespace QINilpotent.PaperII.Rotations
open Module
open scoped RealInnerProductSpace InnerProduct

variable {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    {A B : Module.End ℝ U} {u v w : U}
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]
    {a b z : Z} {L : Module.End ℝ Z}
variable (s : System U Z)

noncomputable def System.coeff : Module.End ℝ U →ₗ[ℝ] Z :=
  ∑ i, (pair (s.J (s.long.e i))).smulRight (s.long.e i)

theorem System.coeff_apply (A : Module.End ℝ U) :
    s.coeff A = ∑ i, pair (s.J (s.long.e i)) A • s.long.e i := by
  simp only [System.coeff,LinearMap.sum_apply,LinearMap.smulRight_apply]

theorem System.coeff_J (a : Z) :
    s.coeff (s.J a) = ((finrank ℝ U : ℝ) / 2) • a := by
  simp only [s.coeff_apply,s.pair_J,mul_smul,← Finset.smul_sum,s.long.total]

theorem System.dot_coeff (a : Z) (A : Module.End ℝ U) :
    s.long.dot a (s.coeff A) = pair (s.J a) A := by
  rw [s.coeff_apply,map_sum]
  conv_rhs => rw [← s.long.total a]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [s.long.symm,mul_comm]

noncomputable def System.D : Module.End ℝ (Module.End ℝ U) where
  toFun A := A - ∑ i, s.J (s.long.e i) * A * s.J (s.long.e i) + s.J (s.coeff A)
  map_add' A B := by
    simp only [mul_add,add_mul,Finset.sum_add_distrib,map_add]
    abel
  map_smul' r A := by
    simp only [RingHom.id_apply,mul_smul_comm,smul_mul_assoc,map_smul,← Finset.smul_sum,
      smul_add,smul_sub]

theorem System.D_apply (A : Module.End ℝ U) :
    s.D A = A - ∑ i, s.J (s.long.e i) * A * s.J (s.long.e i) + s.J (s.coeff A) := rfl

theorem System.self_adjoint (A B : Module.End ℝ U) : pair (s.D A) B = pair A (s.D B) := by
  rw [s.D_apply,s.D_apply,map_add (pair),LinearMap.add_apply,map_add,map_sub (pair),
    LinearMap.sub_apply,map_sub,map_sum (pair),LinearMap.sum_apply,map_sum,
    ← s.dot_coeff,s.long.symm,s.dot_coeff,pair_symm (s.J _) A]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  rw [cyclic,cyclic,pair_symm,cyclic]

end QINilpotent.PaperII.Rotations
