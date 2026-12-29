module

public import QINilpotent.PaperI.FreeModel.Graded
public import QINilpotent.PaperI.BoxFamily.Free

/-! Free changes of generators. The scaling of each letter takes
place on the free group before passing to the assigned images. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry.Free
open Module PaperII
open scoped ContDiff

namespace Model
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {c : ℕ} (F : Model V c)

noncomputable def substitution : Substitution F.H where
  act B := F.hom F.H.central le_rfl (F.i.comp B)
  cont _ := F.cont _ _ _
  lift _ := F.hom_lift _ _ _

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M}
variable {n : ℕ} (C : CentralFiltration d n) (le : n ≤ c) (A : V →ₗ[ℝ] M)

theorem hom_substitution (B : V →ₗ[ℝ] V) :
    (F.hom C le A).comp (F.substitution.act B) = F.hom C le (A.comp B) := by
  refine F.unique _ _ _ fun v => ?_
  rw [MonoidHom.comp_apply,F.substitution.lift,F.hom_lift]
  rfl

theorem hom_comp {K N : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
    {a : ExpChart K N} {m : ℕ} (D : CentralFiltration a m) (hm : m ≤ c)
    (f : H →* K) (hf : Continuous f) :
    f.comp (F.hom C le A) = F.hom D hm ((d.logHom a f hf).toLinearMap.comp A) := by
  refine F.unique _ _ _ fun v => ?_
  rw [MonoidHom.comp_apply,F.hom_lift]
  exact (d.exp_logHom a f hf (A v)).symm

variable {ι : Type*} (b : Basis ι ℝ V) (X : ι → M)

theorem letter (i : ι) (t : ℝ) :
    F.hom C le (b.constr ℝ X) (F.e.exp (t • F.i (b i))) = d.exp (t • X i) := by
  rw [← map_smul F.i,F.hom_generator,map_smul (b.constr ℝ X),b.constr_basis]

theorem scaled_letter (B : V →ₗ[ℝ] V) (i : ι) (r : ℝ) (h : B (b i) = r • b i) :
    F.hom C le (b.constr ℝ X) (F.substitution.act B (F.H.horizontal.lift (b i))) =
      d.exp (r • X i) := by
  rw [F.substitution.lift,h,F.hom_lift,map_smul (b.constr ℝ X),b.constr_basis]

end Model

end QINilpotent.PaperI.Geometry.Free
