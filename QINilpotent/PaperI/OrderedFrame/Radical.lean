module

public import QINilpotent.PaperI.OrderedFrame.Squares

/-! Jacobi identifies the symmetric block with the passive subspace.
The full matrix of a radical vector determines it modulo the common kernel. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set Module Traces Transport


namespace Ordered

variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    [Fintype ι] [DecidableEq ι] (F : Transport.Frame T ι)

noncomputable def regularPart : U →ₗ[ℝ] U :=
  ∑ i, (F.x i).smulRight (F.e i)

theorem regularPart_apply (v : U) : regularPart F v = ∑ i, F.x i v • F.e i := by
  simp [regularPart]

noncomputable def remainder : U →ₗ[ℝ] U := LinearMap.id - regularPart F

theorem remainder_mem (v : U) : remainder F v ∈ radical T := by
  rw [remainder,LinearMap.sub_apply,LinearMap.id_apply,regularPart_apply]
  exact F.span v

theorem regularPart_add (v : U) : regularPart F v + remainder F v = v := by
  simp [remainder]

theorem remainder_radical {r : U} (hr : r ∈ radical T) : remainder F r = r := by
  simp [remainder,regularPart_apply,fun i => F.vanish i r hr]

theorem regularPart_basis (i : ι) : regularPart F (F.e i) = F.e i := by
  simp [regularPart_apply,F.eval,ite_smul]

theorem remainder_basis (i : ι) : remainder F (F.e i) = 0 := by
  simp [remainder,regularPart_basis]

variable (h : Reduced T) {r : U}
include h

theorem last_expansion (hr : r ∈ radical T) (v w : U) :
    T.T v w r = ∑ i, ∑ j, F.x i v * (F.x j w * T.T (F.e i) (F.e j) r) := by
  conv_lhs => rw [← regularPart_add F v,← regularPart_add F w]
  rw [map_add T.T,LinearMap.add_apply,LinearMap.add_apply,h _ (remainder_mem F v) _ _ hr,
    add_zero,map_add,LinearMap.add_apply,h.lrr _ (remainder_mem F w) hr,add_zero]
  simp only [regularPart_apply,map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,
    smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem common_of_entries (hr : r ∈ radical T)
    (hz : ∀ i j, T.T (F.e i) (F.e j) r = 0) : r ∈ T.common := by
  apply T.mem_common.mpr
  intro v w
  rw [last_expansion F h hr]
  simp [hz]

omit h in
theorem skew_part (r v w : U) : T.T r v w = T.T w v r - T.T v w r := by
  have hc := T.cyclic r v w
  rw [T.skew w r] at hc
  linarith

theorem passive_of_symmetric (hr : r ∈ radical T)
    (hs : ∀ i j : Miss F, T.T (F.e i) (F.e j) r = T.T (F.e j) (F.e i) r) :
    r ∈ T.first := by
  apply T.mem_first.mpr
  intro v w
  rw [skew_part, last_expansion F h hr,last_expansion F h hr,sub_eq_zero,Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [full_symmetry F hr hs j i]
    ring

theorem radical_eq (all : ∀ i, Available F i) : radical T = T.first := by
  refine le_antisymm (fun r hr => passive_of_symmetric F h hr ?_) (first_le_radical T)
  exact fun i => (i.property (all i)).elim

end Ordered

end QINilpotent.PaperI
