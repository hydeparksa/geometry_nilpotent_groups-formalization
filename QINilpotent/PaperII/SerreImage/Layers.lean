module

public import QINilpotent.PaperII.SerreImage.Letters
public import QINilpotent.PaperII.SerreLayers.Bracket

/-! The images of the positive layers contain the horizontal orbit of the top generator and all its brackets. -/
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

noncomputable def project : Positive K A →ₗ[K] L :=
  (projl (identity K L)).comp t.hom.toLinearMap

noncomputable def image (b : ℤ) := (layer K A none b).map t.project

theorem right_zero (k : p ∈ above K A none) : projr (identity K L) (t.hom p) = 0 := by
  let f := (projr (identity K L)).comp t.hom
  have e : above K A none ≤ f.ker.toSubmodule := by
    refine above_le ?_ ?_
    · change projr (identity K L) (t.hom (gen K A none)) = 0
      rw [t.extra,projr_inl_apply]
    intro i u m
    change f u = 0 at m
    change f ⁅gen K A i,u⁆ = 0
    rw [f.map_lie,m,lie_zero]
  exact e k

theorem lifted (k : p ∈ above K A none) :
    t.hom p = inl (identity K L) (t.project p) := by
  apply SemiDirectSum.ext
  · rfl
  exact t.right_zero k

theorem start : x ∈ t.image 1 := by
  refine ⟨_,layer_extra _ _ _,?_⟩
  change projl (identity K L) (t.hom (gen K A none)) = _
  rw [t.extra,projl_inl_apply]

theorem stable (k : 0 < b) (i : ι) (m : y ∈ t.image b) : F i y ∈ t.image b := by
  obtain ⟨u,h,rfl⟩ := m
  let j : Node (none : Option ι) := ⟨some i,by simp⟩
  refine ⟨_,layer_step j h,?_⟩
  change projl _ (t.hom ⁅gen K A (some i),u⁆) = _
  rw [LieHom.map_lie,t.simple,t.lifted (layer_le k h),right_left,projl_inl_apply]
  rfl

theorem bracket {z : L} (h : 0 < b) (k : 0 < c)
    (u : y ∈ t.image b) (v : z ∈ t.image c) : ⁅y,z⁆ ∈ t.image (b+c) := by
  obtain ⟨u,r,rfl⟩ := u
  obtain ⟨v,s,rfl⟩ := v
  refine ⟨_,layer_lie r s,?_⟩
  change projl _ (t.hom ⁅u,v⁆) = _
  rw [LieHom.map_lie,t.lifted (layer_le h r),t.lifted (layer_le k s),
    ← LieHom.map_lie,projl_inl_apply]

end Placement

end QINilpotent.PaperII.Serre
