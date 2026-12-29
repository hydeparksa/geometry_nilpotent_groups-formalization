module

public import QINilpotent.PaperII.Rotations.Image

/-! Long multiplicity one. The skew normaliser centralises
the complex structure. Removing the trace along this structure
leaves the special unitary summand. -/
@[expose] public section
namespace QINilpotent.PaperII.Rotations
open Module
open scoped RealInnerProductSpace InnerProduct

variable {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    {A B : Module.End ℝ U} {u v w : U}
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]
    {a b z : Z} {L : Module.End ℝ Z}
variable (s : System U Z)

theorem Frame.line (f : Frame U) (h : finrank ℝ U = 1) (k : A ∈ f.skew) : A = 0 := by
  have t : Subsingleton (Fin (finrank ℝ U)) := by rw [h]; infer_instance
  have z (i : Fin (finrank ℝ U)) : A (f.e i) = 0 := by
    rw [← f.total (A (f.e i))]
    exact Finset.sum_eq_zero fun j _ => by rw [Subsingleton.elim j i,f.perp k,zero_smul]
  apply LinearMap.ext
  intro u
  rw [← f.total u,map_sum]
  simp only [map_smul,z,smul_zero,Finset.sum_const_zero,LinearMap.zero_apply]

theorem System.complex_normaliser (r : finrank ℝ Z = 1) : s.normaliser = s.central := by
  refine le_antisymm ?_ s.central_le
  rintro A ⟨L,h⟩
  have e := s.long.line r h.long
  subst L
  exact h

theorem System.complex (c : s.compatible) (p : 0 < finrank ℝ U) (r : finrank ℝ Z = 1) :
    s.image = s.normaliser ∧ s.image = s.primitive ⊔ LinearMap.range s.J := by
  have w : s.weight ≠ 0 := by
    rw [System.weight,r,Nat.cast_one]
    linarith [show (0:ℝ) < finrank ℝ U by exact_mod_cast p]
  have i := s.image_le c
  have l := sup_le s.primitive_le (s.generators_le w)
  have m : s.normaliser ≤ s.primitive ⊔ LinearMap.range s.J := by
    rw [s.complex_normaliser r]
    intro A a
    let z := ((finrank ℝ U : ℝ) / 2)⁻¹ • s.coeff A
    have j : s.J z ∈ s.normaliser := i (s.generators_le w (LinearMap.mem_range_self _ _))
    rw [s.complex_normaliser r] at j
    refine Submodule.mem_sup.mpr ⟨A - s.J z,⟨s.central.sub_mem a j,?_⟩,
      _,LinearMap.mem_range_self s.J z,sub_add_cancel _ _⟩
    change s.coeff (A - s.J z) = 0
    rw [map_sub,s.coeff_J]
    unfold z
    rw [smul_inv_smul₀ (by positivity),sub_self]
  exact ⟨le_antisymm i (le_trans m l),le_antisymm (le_trans i m) l⟩

end QINilpotent.PaperII.Rotations
