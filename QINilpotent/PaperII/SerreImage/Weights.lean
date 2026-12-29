module

public import QINilpotent.PaperII.SerreImage.Layers

/-! Any derivation diagonal on the chosen generators reads the multidegree of each image. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra
open LieAlgebra.SemiDirectSum

variable {K ι L : Type*} [Field K] [LieRing L] [LieAlgebra K L] {A : Datum (Option ι)}
    {x y : L} {F : ι → LieDerivation K L L} {b c : ℤ} {i j : ι}
    {d : Option ι → ℤ} {p : Positive K A}
namespace Placement
variable [DecidableEq ι] (t : Placement A x F)
include t

variable [Fintype ι] {D : LieDerivation K L L} {r : Option ι → K}

omit [Fintype ι] [DecidableEq ι] in
theorem letter_weight (u : D x = r none • x) (v : ∀ i, ⁅D,F i⁆ = r (some i) • F i)
    (j : Option ι) :
    ⁅inr (identity K L) D,t.hom (gen K A j)⁆ = r j • t.hom (gen K A j) := by
  cases j with
  | none => rw [t.extra,right_left,identity,LieHom.id_apply,u,map_smul]
  | some i => rw [t.simple,← LieHom.map_lie,v,map_smul]

theorem eigen (u : D x = r none • x) (v : ∀ i, ⁅D,F i⁆ = r (some i) • F i)
    (m : p ∈ slice K A d) :
    ⁅inr (identity K L) D,t.hom p⁆ = evalLabel r d • t.hom p := by
  refine Submodule.span_induction (p := fun y _ =>
    ⁅inr (identity K L) D,t.hom y⁆ = evalLabel r d • t.hom y) ?_ ?_ ?_ ?_ m
  · intro y w
    clear m
    induction w with
    | letter i => rw [eval_unit,t.letter_weight u v]
    | bracket _ _ h g =>
      rw [LieHom.map_lie,leibniz_lie,h,g,smul_lie,lie_smul,eval_add,add_smul]
  · simp
  · intro y z _ _ h g
    rw [map_add,lie_add,h,g,smul_add]
  intro a y _ h
  rw [map_smul,lie_smul,h,smul_comm]

theorem project_eigen (u : D x = r none • x) (v : ∀ i, ⁅D,F i⁆ = r (some i) • F i)
    (a : 0 < d none) (m : p ∈ slice K A d) :
    D (t.project p) = evalLabel r d • t.project p := by
  have g := t.eigen u v m
  rw [t.lifted (layer_le a (slice_layer m rfl)),right_left,← map_smul] at g
  exact inl_injective (identity K L) g

end Placement

end QINilpotent.PaperII.Serre
