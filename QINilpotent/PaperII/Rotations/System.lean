module

public import QINilpotent.PaperII.Rotations.Frame

/-! The Clifford action on the short parameter space. Record the
polarised identity and the sign convention for the trace pairing.
On skew operators this is half the Hilbert–Schmidt product. -/
@[expose] public section
namespace QINilpotent.PaperII.Rotations
open Module
open scoped RealInnerProductSpace InnerProduct

variable {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    {A B : Module.End ℝ U} {u v w : U}
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]
    {a b z : Z} {L : Module.End ℝ Z}

structure System (U Z : Type*) [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z] where
  short : Frame U
  long : Frame Z
  J : Z →ₗ[ℝ] Module.End ℝ U
  skew : ∀ a, J a ∈ short.skew
  anti : ∀ a b, J a * J b + J b * J a = -(2 * long.dot a b) • (1 : Module.End ℝ U)

noncomputable def pair : Module.End ℝ U →ₗ[ℝ] Module.End ℝ U →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun A B => -LinearMap.trace ℝ U (A * B) / 2)
    (by intro A B C; rw [add_mul,map_add]; ring)
    (by intro r A B; rw [smul_mul_assoc,map_smul,smul_eq_mul,smul_eq_mul]; ring)
    (by intro A B C; rw [mul_add,map_add]; ring)
    (by intro r A B; rw [mul_smul_comm,map_smul,smul_eq_mul,smul_eq_mul]; ring)

omit [FiniteDimensional ℝ U] in
theorem pair_apply (A B : Module.End ℝ U) :
    pair A B = -LinearMap.trace ℝ U (A * B) / 2 := rfl

omit [FiniteDimensional ℝ U] in
theorem pair_symm (A B : Module.End ℝ U) : pair A B = pair B A := by
  rw [pair_apply,pair_apply,LinearMap.trace_mul_comm]

omit [FiniteDimensional ℝ U] in
theorem cyclic (A B C : Module.End ℝ U) : pair (A * B) C = pair A (B * C) := by
  rw [pair_apply,pair_apply,mul_assoc]

variable (s : System U Z)

theorem System.square (h : s.long.dot a a = 1) : s.J a * s.J a = -1 := by
  apply smul_right_injective _ (two_ne_zero : (2 : ℝ) ≠ 0)
  dsimp only
  rw [two_smul,s.anti,h,mul_one,neg_smul,smul_neg]

theorem System.pair_J (a b : Z) :
    pair (s.J a) (s.J b) = (finrank ℝ U : ℝ) / 2 * s.long.dot a b := by
  have t := congrArg (LinearMap.trace ℝ U) (s.anti a b)
  rw [map_add,map_smul,smul_eq_mul,LinearMap.trace_one,LinearMap.trace_mul_comm ℝ (s.J b)] at t
  rw [pair_apply]
  linarith

end QINilpotent.PaperII.Rotations
