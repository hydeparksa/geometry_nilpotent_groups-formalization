module

public import QINilpotent.PaperI.UpperForm.Adjustment
public import QINilpotent.PaperI.TransportForms.Tensor

/-! Changing the first section leaves the tensor and the passive block intact and kills all pairings with the regular representatives. -/
@[expose] public section
namespace QINilpotent.PaperI.Upper
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Ordered
open scoped RealInnerProductSpace

variable {M U : Type*} [LieRing M] [LieAlgebra ℝ M] [AddCommGroup U] [Module ℝ U]
    {I : LieIdeal ℝ M} (V : Piece I (second I) U) (p : Dual ℝ M)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Diagonal (tensor V p) ι)
    (kill : ∀ a ∈ fourth I, p a = 0)
open LieSubmodule

noncomputable def corrected : Piece I (second I) U where
  le := V.le
  p := V.p
  zero := V.zero
  s := V.s + adjust V p A
  mem x := I.add_mem (V.mem x) (second_le _ (adjust_mem V p A x))
  inv x := by rw [LinearMap.add_apply,map_add,V.inv,V.kill _ (adjust_mem V p A x),add_zero]

include kill

theorem corrected_tau (x y : U) : Loops.tau (corrected V p A) p x y =
    Loops.tau V p x y + (∑ i, A.x i x * coefficient V p A i y) -
      ∑ i, A.x i y * coefficient V p A i x := by
  change p ⁅V.s x + adjust V p A x,V.s y + adjust V p A y⁆ = p ⁅V.s x,V.s y⁆ + _ - _
  rw [add_lie,lie_add,lie_add,map_add,map_add,map_add,kill _ (two_left
    (adjust_mem V p A x) (adjust_mem V p A y)),add_zero,← lie_skew (adjust V p A x) (V.s y),map_neg,
    adjust_value,adjust_value,sub_eq_add_neg]

theorem clean (i : ι) (y : U) : Loops.tau (corrected V p A) p (A.e i) y = 0 := by
  rw [corrected_tau V p A kill]
  simp only [A.xe,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [coefficient_apply,add_neg_cancel_left]
  exact sub_eq_zero.mpr (Finset.sum_congr rfl fun j _ => by rw [coefficient_e,mul_comm])

theorem unchanged {x y : U} (hx : x ∈ (tensor V p).first) (hy : y ∈ (tensor V p).first) :
    Loops.tau (corrected V p A) p x y = Loops.tau V p x y := by
  simp [corrected_tau V p A kill,(A.first x).mp hx,(A.first y).mp hy]

theorem corrected_tensor : tensor (corrected V p A) p = tensor V p := by
  have inv : Transport.Reading I p (0 : ℝ →ₗ[ℝ] M) :=
    ⟨kill,fun _ _ _ => by simp⟩
  have he : (tensor (corrected V p A) p).T = (tensor V p).T := by
    ext x y z
    let W := corrected V p A
    have hh := inv.project V (W.mem x) (W.mem y) (W.mem z)
    change (tensor V p).T (W.p (W.s x)) (W.p (W.s y)) (W.p (W.s z)) = _ at hh
    rw [W.inv,W.inv,W.inv] at hh
    exact hh.symm
  exact Triple.mk.injEq _ _ _ _ _ _ |>.mpr he

end QINilpotent.PaperI.Upper
