module

public import QINilpotent.PaperII.TraceCasimir.Dual

/-! The quadratic Casimir commutes with the image and has trace the dimension of that image. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    {F G : End K W} {x y : W}
attribute [local instance 100] LieRing.ofAssociativeRing
variable {ι : Type*} [DecidableEq ι] {A : Datum ι} (t : Chevalley K A (End K W))
variable {J : Type*} [Fintype J] [DecidableEq J] (h : (tracePair t).Nondegenerate)
    (b : Basis J K t.generated)

noncomputable def casimir : End K W :=
  ∑ i, t.generated.incl (b i) * t.generated.incl (dualFrame t h b i)

theorem casimir_trace : LinearMap.trace K W (casimir t h b) = (Fintype.card J : K) := by
  rw [casimir,map_sum]
  calc
    _ = ∑ _ : J, (1:K) := by
      apply Finset.sum_congr rfl
      intro i _
      change tracePair t (b i) (dualFrame t h b i) = 1
      rw [trace_symm,dual_coord,Basis.repr_self,Finsupp.single_eq_same]
    _ = _ := by simp

theorem casimir_sum (x : t.generated) :
    (∑ i, t.generated.incl (b i) * t.generated.incl ⁅dualFrame t h b i,x⁆) =
      ∑ j, t.generated.incl ⁅x,b j⁆ * t.generated.incl (dualFrame t h b j) := by
  simp only [dual_commutator,Finset.mul_sum,mul_smul_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [← smul_mul_assoc]
  rw [← Finset.sum_mul,expand_frame]

theorem casimir_commute (x : t.generated) : Commute (casimir t h b) x.val := by
  have e := casimir_sum t h b x
  simp only [LieHom.map_lie,Ring.lie_def,mul_sub,sub_mul,Finset.sum_sub_distrib,
    ← mul_assoc] at e
  apply sub_eq_zero.mp
  rw [casimir,Finset.sum_mul,Finset.mul_sum]
  simp only [← mul_assoc]
  change ((∑ i, t.generated.incl (b i) * t.generated.incl (dualFrame t h b i) *
      t.generated.incl x) - ∑ i, t.generated.incl x * t.generated.incl (b i) *
      t.generated.incl (dualFrame t h b i)) = 0
  exact sub_eq_zero.mpr (sub_left_inj.mp e)

end QINilpotent.PaperII.Serre
