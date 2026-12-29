module

public import QINilpotent.PaperII.SevenMatrix.Form

/-! The embedding consists of the off-diagonal matrix and the cross product. Block diagonal matrices differentiate this family. -/
@[expose] public section
namespace QINilpotent.PaperII.Seven
open Module Set
open Images
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {A : End ℝ U}

theorem raw_skew (u : U) : raw u ∈ skewAdjointLieSubalgebra wide := by
  apply (mem _).mpr
  intro x y
  simp only [wide_apply,raw_apply,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    smul_eq_mul,cross_skew,symmetric x.2 u]
  ring

noncomputable def T : U →ₗ[ℝ] W where
  toFun u := ⟨raw u,raw_skew u⟩
  map_add' u v := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change raw (u+v) x = raw u x + raw v x
    rw [raw_apply,raw_apply,raw_apply]
    apply Prod.ext
    · simp [mul_add]
    simp only [Prod.snd_add,smul_add,map_add,LinearMap.add_apply]
    abel
  map_smul' t v := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change raw (t • v) x = t • raw v x
    rw [raw_apply,raw_apply]
    apply Prod.ext
    · simp; ring
    simp [smul_add,smul_comm x.1 t]

theorem T_apply (u : U) (x : S) : (T u).val x = (6*b u x.2,x.1 • u + cross u x.2) := rfl

noncomputable def diag (h : Preserves A) : W :=
  ⟨(0 : End ℝ ℝ).prodMap A,(mem _).mpr (by
    intro x y
    simp [wide_apply,h.1])⟩

theorem diag_apply (h : Preserves A) (x : S) : (diag h).val x = (0,A x.2) := rfl

theorem natural (h : Preserves A) (u : U) : ⁅diag h,T u⁆ = T (A u) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  change (diag h).val ((T u).val x) - (T u).val ((diag h).val x) = _
  rw [T_apply,T_apply,T_apply,diag_apply,diag_apply]
  apply Prod.ext
  · simp [h.1]
  simp [h.2]
  abel

end QINilpotent.PaperII.Seven
