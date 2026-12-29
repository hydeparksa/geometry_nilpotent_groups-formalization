module

public import QINilpotent.PaperII.Rotations.Calculation

/-! The image on skew endomorphisms. In the root application
the commutator formula for elementary rotations supplies the
normalisation hypothesis. -/
@[expose] public section
namespace QINilpotent.PaperII.Rotations
open Module
open scoped RealInnerProductSpace InnerProduct

variable {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    {A B : Module.End ℝ U} {u v w : U}
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]
    {a b z : Z} {L : Module.End ℝ Z}
variable (s : System U Z)

noncomputable def System.image : Submodule ℝ (Module.End ℝ U) := s.short.skew.map s.D

def System.compatible : Prop := ∀ u v, s.D (s.short.plane u v) ∈ s.normaliser

theorem System.image_le (h : s.compatible) : s.image ≤ s.normaliser :=
  Submodule.map_le_iff_le_comap.mpr (s.short.test _ h)

theorem System.of_eigen (a : A ∈ s.short.skew) {c : ℝ} (n : c ≠ 0) (e : s.D A = c • A) :
    A ∈ s.image :=
  ⟨_,s.short.skew.smul_mem c⁻¹ a,by rw [map_smul,e,inv_smul_smul₀ n]⟩

noncomputable def System.weight (_s : System U Z) : ℝ := 3 - (finrank ℝ Z : ℝ) + (finrank ℝ U : ℝ) / 2

theorem System.clifford_eigen (a : A ∈ LinearMap.range s.J) : s.D A = s.weight • A := by
  obtain ⟨z,rfl⟩ := a
  exact s.D_J z

theorem System.generators_le (n : s.weight ≠ 0) : LinearMap.range s.J ≤ s.image := by
  rintro _ ⟨z,rfl⟩
  exact s.of_eigen (s.skew z) n (s.D_J z)

noncomputable def System.primitive : Submodule ℝ (Module.End ℝ U) :=
  s.central ⊓ LinearMap.ker s.coeff

theorem System.primitive_eigen (a : A ∈ s.primitive) :
    s.D A = ((1 : ℝ) + finrank ℝ Z) • A := by
  rw [s.D_central a.1,LinearMap.mem_ker.mp a.2,map_zero,add_zero]

theorem System.primitive_le : s.primitive ≤ s.image := by
  intro A a
  exact s.of_eigen (s.central_iff.mp a.1).1 (by positivity) (s.primitive_eigen a)

theorem System.direct (p : 0 < finrank ℝ U) :
    Disjoint s.primitive (LinearMap.range s.J) := by
  apply Submodule.disjoint_def.mpr
  rintro _ a ⟨z,rfl⟩
  have t := LinearMap.mem_ker.mp a.2
  rw [s.coeff_J] at t
  rw [(smul_eq_zero.mp t).resolve_left (by positivity),map_zero]

end QINilpotent.PaperII.Rotations
