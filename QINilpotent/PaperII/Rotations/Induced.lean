module

public import QINilpotent.PaperII.Rotations.Plane

/-! A skew operator preserving the subspace of generators by
commutator induces a unique skew operator on the long space.
The formula uses the trace pairing and no choice of inverse. -/
@[expose] public section
namespace QINilpotent.PaperII.Rotations
open Module
open scoped RealInnerProductSpace InnerProduct

variable {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    {A B : Module.End ℝ U} {u v w : U}
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]
    {a b z : Z} {L : Module.End ℝ Z}
variable (s : System U Z)

theorem System.injective (p : 0 < finrank ℝ U) : Function.Injective s.J := by
  intro a b h
  have t := congrArg s.coeff h
  rw [s.coeff_J,s.coeff_J] at t
  exact smul_right_injective _ (by positivity : (finrank ℝ U : ℝ) / 2 ≠ 0) t

noncomputable def System.induced (A : Module.End ℝ U) : Module.End ℝ Z where
  toFun z := ((finrank ℝ U : ℝ) / 2)⁻¹ • s.coeff (A * s.J z - s.J z * A)
  map_add' x y := by
    rw [map_add,mul_add,add_mul,add_sub_add_comm,map_add,smul_add]
  map_smul' r x := by
    rw [map_smul,mul_smul_comm,smul_mul_assoc,← smul_sub,map_smul,smul_comm]
    rfl

theorem System.induced_apply (p : 0 < finrank ℝ U)
    (h : ∀ z, A * s.J z - s.J z * A ∈ LinearMap.range s.J) (z : Z) :
    A * s.J z - s.J z * A = s.J (s.induced A z) := by
  obtain ⟨b,e⟩ := h z
  change _ = s.J (((finrank ℝ U : ℝ) / 2)⁻¹ • s.coeff (A * s.J z - s.J z * A))
  rw [← e,s.coeff_J,inv_smul_smul₀ (by positivity)]

theorem System.normaliser_iff (p : 0 < finrank ℝ U) :
    A ∈ s.normaliser ↔ A ∈ s.short.skew ∧
      ∀ z, A * s.J z - s.J z * A ∈ LinearMap.range s.J := by
  constructor
  · rintro ⟨L,h⟩
    exact ⟨h.short,fun z => ⟨L z,(h.action z).symm⟩⟩
  rintro ⟨a,h⟩
  refine ⟨s.induced A,a,?_,s.induced_apply p h⟩
  intro x y
  apply mul_left_cancel₀ (by positivity : (finrank ℝ U : ℝ) / 2 ≠ 0)
  rw [mul_neg,← s.pair_J,← s.pair_J,← s.induced_apply p h,← s.induced_apply p h,
    map_sub (pair),LinearMap.sub_apply,map_sub,cyclic,cyclic,pair_symm A,cyclic]
  abel

variable {s}

theorem System.Acts.unique {M : Module.End ℝ Z} (h : s.Acts A L) (k : s.Acts A M)
    (p : 0 < finrank ℝ U) : L = M := by
  apply LinearMap.ext
  intro z
  exact s.injective p ((h.action z).symm.trans (k.action z))

end QINilpotent.PaperII.Rotations
