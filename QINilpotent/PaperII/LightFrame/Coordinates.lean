module

public import QINilpotent.PaperII.LightFrame.Plane

/-! Construct the plane for any non-zero Euclidean parameter space by adjoining one positive and one negative coordinate. -/
@[expose] public section
namespace QINilpotent.PaperII.LightFrame
open Module Set LieAlgebra
open Matrix OrthogonalModel RankOne
open scoped RealInnerProductSpace

variable {I U : Type*} [DecidableEq I] [Fintype I] [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] {s : Signs ℝ I} {t i j : I}
    {X Y : Matrix I I ℝ} {a b : I → ℝ} {u v w : U} {r : ℝ}
attribute [local instance 100] LieRing.ofAssociativeRing

abbrev Index (I : Type*) := Option (Option I)

def sign (I : Type*) : Signs ℝ (Index I) where
  ε := fun i => i.elim (-1) (fun _ => 1)
  sq := by intro i; cases i <;> norm_num

noncomputable def transverse (b : OrthonormalBasis I ℝ U) : U →ₗ[ℝ] (Index I → ℝ) where
  toFun u i := i.elim 0 (fun j => j.elim 0 (fun k => ⟪b k,u⟫))
  map_add' u v := by
    funext j
    rcases j with _|(_|k) <;> simp [inner_add_right]
  map_smul' t v := by
    funext j
    rcases j with _|(_|k) <;> simp [real_inner_smul_right]

omit [DecidableEq I] in
theorem transverse_form (b : OrthonormalBasis I ℝ U) (u v : U) :
    (sign I).form (transverse b u) (transverse b v) = ⟪u,v⟫ := by
  simp [Signs.form,Signs.flat,dotProduct,Fintype.sum_option,sign,transverse]
  simp_rw [real_inner_comm (x := u)]
  exact b.sum_inner_mul_inner _ _

noncomputable def coordinates (b : OrthonormalBasis I ℝ U) (unit : ∃ u : U, ‖u‖ = 1) :
    Plane (sign I) none (some none) U where
  signature := ⟨rfl,by rintro (_|j) e; exact (e rfl).elim; rfl⟩
  apart := by simp
  dimension := by
    have m : 0 < Fintype.card I := by
      by_contra! h
      have : IsEmpty I := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
      obtain ⟨u,n⟩ := unit
      have t := b.sum_inner_mul_inner u u
      simp [n] at t
    rw [Fintype.card_option,Fintype.card_option]
    omega
  unit := unit
  E := transverse b
  time := fun _ => rfl
  space := fun _ => rfl
  product := transverse_form b
  full := by
    intro z
    let w : EuclideanSpace ℝ I := WithLp.toLp 2 (fun j => z (some (some j)))
    refine ⟨(z none + z (some none))/2,(z none - z (some none))/2,b.repr.symm w,?_⟩
    funext j
    rcases j with _|(_|k)
    · simp [ray,transverse]; ring
    · simp [ray,transverse]; ring
    simp [ray,transverse,← b.repr_apply_apply,w]

end QINilpotent.PaperII.LightFrame
