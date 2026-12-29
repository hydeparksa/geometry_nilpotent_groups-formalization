module

public import QINilpotent.PaperII.SevenModule.Letters

/-! The Cartan relations for the seven lines and an auxiliary positive form making raising and lowering adjoint. -/
@[expose] public section
namespace QINilpotent.PaperII.Seven
open Module Set
open Images
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra



set_option maxHeartbeats 650000 in
theorem move (i j k : Bool) (v : U) : neutral F E i j (F k v) =
    F k (neutral F E i j v) + rules.scale i j k • F (rules.index i j k) v := by
  cases i <;> cases j <;> cases k <;> ext <;>
    simp [neutral_apply,F,E,rules,pairRules] <;> ring

noncomputable def peak : Peak rules U where
  top := top
  F := F
  E := E
  killed := killed
  marked := marked
  move := move

noncomputable def B : LinearMap.BilinForm ℝ U where
  toFun x :=
    { toFun := fun y => x.1*y.1 + x.2.1*y.2.1 + x.2.2.1*y.2.2.1 +
        2*x.2.2.2.1*y.2.2.2.1 + x.2.2.2.2.1*y.2.2.2.2.1 +
        x.2.2.2.2.2.1*y.2.2.2.2.2.1 + x.2.2.2.2.2.2*y.2.2.2.2.2.2
      map_add' := by intros; simp; ring
      map_smul' := by intros; simp; ring }
  map_add' := by intros; apply LinearMap.ext; intro z; simp; ring
  map_smul' := by intros; apply LinearMap.ext; intro z; simp; ring

theorem positive : peak.Positive B := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨a,b,c,d,e,f,g⟩ h
    simp [B] at h
    ext <;> simp only [Prod.fst_zero,Prod.snd_zero] <;>
      nlinarith [sq_nonneg a,sq_nonneg b,sq_nonneg c,sq_nonneg d,
        sq_nonneg e,sq_nonneg f,sq_nonneg g]
  · intro x y
    simp [B]
    ring
  intro i x y
  cases i <;> simp [peak,B,F,E]; ring

end QINilpotent.PaperII.Seven
