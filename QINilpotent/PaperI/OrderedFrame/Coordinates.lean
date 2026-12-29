module

public import QINilpotent.PaperI.OrderedFrame.Rank

/-! Coordinates for the missing block are taken in its actual image.
Thus no additional equations are needed to record linear dependencies
between the matrix entries. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set Module Traces Transport


namespace Ordered

variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    [Fintype ι] [DecidableEq ι] (F : Transport.Frame T ι)

abbrev Axis := Fin (finrank ℝ (LinearMap.range (block F)))

noncomputable def axes : Basis (Axis F) ℝ (LinearMap.range (block F)) :=
  Module.finBasis ℝ _

noncomputable def read (k : Axis F) : Dual ℝ U :=
  ((axes F).coord k).comp (block F).rangeRestrict

noncomputable def entry (i j : Miss F) (k : Axis F) : ℝ := (axes F k).val i j

noncomputable def matrix (a : Axis F → ℝ) : LinearMap.range (block F) :=
  ∑ k, a k • axes F k

theorem matrix_apply (a : Axis F → ℝ) (i j : Miss F) :
    (matrix F a).val i j = ∑ k, entry F i j k * a k := by
  simp only [matrix,Submodule.coe_sum,Submodule.coe_smul,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,entry]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem matrix_coord (a : Axis F → ℝ) (k : Axis F) :
    (axes F).coord k (matrix F a) = a k :=
  congrFun ((axes F).repr_sum_self a) k

theorem matrix_read (v : U) : matrix F (fun k => read F k v) = (block F).rangeRestrict v :=
  (axes F).sum_repr _

theorem entry_expansion (v : U) (i j : Miss F) :
    block F v i j = ∑ k, entry F i j k * read F k v := by
  rw [← matrix_apply, matrix_read]
  rfl

theorem matrix_projection (a : Axis F → ℂ) (p : Dual ℝ ℂ) (i j : Miss F) :
    (matrix F (fun k => p (a k))).val i j = p (∑ k, entry F i j k • a k) := by
  simp only [matrix_apply,map_sum,map_smul,smul_eq_mul]

theorem matrix_real (a : Axis F → ℂ) (p : Dual ℝ ℂ) :
    ∃ v, ∀ i j, block F v i j = p (∑ k, entry F i j k • a k) := by
  obtain ⟨v,hv⟩ := (matrix F (fun k => p (a k))).property
  exact ⟨v,fun i j => by rw [hv,matrix_projection]⟩

theorem matrix_injective {a : Axis F → ℂ}
    (h : ∀ i j : Miss F, ∑ k, entry F i j k • a k = 0) : a = 0 := by
  funext k
  apply (forall_dual_apply_eq_zero_iff ℝ _).mp
  intro p
  have zero : matrix F (fun k => p (a k)) = 0 := by
    refine Subtype.ext (funext fun i => funext fun j => ?_)
    rw [matrix_projection,h,map_zero]
    rfl
  change p (a k) = 0
  rw [← matrix_coord F (fun k => p (a k)) k,zero,map_zero]

theorem matrix_rank (h : Reduced T) (χ : Miss F → ℂ) (m : ℂ) (a : Axis F → ℂ)
    (eq : ∀ i j, χ j * χ i * m = ∑ k, entry F i j k • a k) :
    (∀ i, χ i * m = 0) ∧ a = 0 := by
  have hm := noone F h χ m (fun p => by simp_rw [eq]; exact matrix_real F a p)
  refine ⟨hm,matrix_injective F fun i j => ?_⟩
  rw [← eq,mul_assoc,hm,mul_zero]

end Ordered

end QINilpotent.PaperI
