module

public import QINilpotent.PaperI.FreeModel.Universal

/-! The drift substitution of Paper I §3. Only the distinguished
letter changes. Its correction involves brackets of the other letters. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry.Free
open Module PaperII
open scoped ContDiff

structure Drift (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (ι T : Type*) where
  b : Basis ι ℝ V
  y : ι
  i : T → ι
  j : T → ι
  hi : ∀ t, i t ≠ y
  hj : ∀ t, j t ≠ y

namespace Drift
variable {V ι T : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Fintype T] {c : ℕ} (D : Drift V ι T) (F : Model V c) (z : T → ℝ)

noncomputable def correction : (T → ℝ) →ₗ[ℝ] F.L :=
  ∑ t, (LinearMap.proj t : (T → ℝ) →ₗ[ℝ] ℝ).smulRight
    (F.e.ad (F.i (D.b (D.i t))) (F.i (D.b (D.j t))))

theorem correction_apply :
    D.correction F z = ∑ t, z t • F.e.ad (F.i (D.b (D.i t))) (F.i (D.b (D.j t))) := by
  simp only [correction,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply]

noncomputable def letters : V →ₗ[ℝ] F.L :=
  F.i + (D.b.coord D.y).smulRight (D.correction F z)

theorem letter (v : V) :
    D.letters F z v = F.i v + D.b.coord D.y v • D.correction F z := rfl

theorem distinguished : D.letters F z (D.b D.y) = F.i (D.b D.y) + D.correction F z := by
  rw [D.letter,Basis.coord_apply,Basis.repr_self,Finsupp.single_eq_same,one_smul]

theorem fixed {k : ι} (h : k ≠ D.y) : D.letters F z (D.b k) = F.i (D.b k) := by
  rw [D.letter,Basis.coord_apply,Basis.repr_self,Finsupp.single_eq_of_ne h.symm,
    zero_smul,add_zero]

noncomputable def hom : F.G →* F.G := F.hom F.H.central le_rfl (D.letters F z)

noncomputable def linear : F.L →L[ℝ] F.L := F.linear F.H.central le_rfl (D.letters F z)

theorem cont : Continuous (D.hom F z) := F.cont _ _ _

theorem hom_lift (v : V) : D.hom F z (F.H.horizontal.lift v) = F.e.exp (D.letters F z v) :=
  F.hom_lift _ _ _ v

theorem exp_linear (x : F.L) : F.e.exp (D.linear F z x) = D.hom F z (F.e.exp x) :=
  F.exp_linear _ _ _ x

theorem linear_lift (v : V) : D.linear F z (F.i v) = D.letters F z v := F.linear_lift _ _ _ v

theorem linear_ad (x y : F.L) :
    D.linear F z (F.e.ad x y) = F.e.ad (D.linear F z x) (D.linear F z y) :=
  F.linear_ad _ _ _ x y

end Drift

end QINilpotent.PaperI.Geometry.Free
