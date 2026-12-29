module

public import QINilpotent.PaperI.OrderedDiagonal.Tensor

/-! A diagonal system includes dual readings and chosen representatives.
The two kernel tests give the bases of V/S and S/C without quotient norms. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set Module Traces Transport


namespace Ordered
variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    [Fintype ι] [DecidableEq ι]

structure Diagonal (T : Triple U ℝ) (ι : Type*) [Fintype ι] [DecidableEq ι] where
  x : ι → Dual ℝ U
  p : ι → Dual ℝ U
  e : ι → U
  s : ι → U
  d : U
  xe : ∀ i j, x i (e j) = if i = j then 1 else 0
  xs : ∀ i j, x i (s j) = 0
  pe : ∀ i j, p i (e j) = 0
  ps : ∀ i j, p i (s j) = if i = j then 1 else 0
  passive : d ∈ T.first
  unit : ∀ i, p i d = 1
  first : ∀ v, v ∈ T.first ↔ ∀ i, x i v = 0
  common : ∀ v, v ∈ T.common ↔ (∀ i, x i v = 0) ∧ ∀ i, p i v = 0
  tensor : ∀ v w z, T.T v w z = ∑ i, x i v * (x i w * p i z - x i z * p i w)

namespace Diagonal
variable (D : Diagonal T ι)

theorem s_mem (i : ι) : D.s i ∈ T.first := (D.first _).mpr (fun j => D.xs j i)

theorem xd (i : ι) : D.x i D.d = 0 := (D.first _).mp D.passive _

noncomputable def visible : U →ₗ[ℝ] U :=
  ∑ i, ((D.x i).smulRight (D.e i) + (D.p i).smulRight (D.s i))

theorem visible_apply (v : U) : D.visible v = ∑ i, (D.x i v • D.e i + D.p i v • D.s i) := by
  simp [visible]

theorem x_visible (v : U) (j : ι) : D.x j (D.visible v) = D.x j v := by
  simp [visible_apply,map_sum,D.xe,D.xs,mul_ite]

theorem p_visible (v : U) (j : ι) : D.p j (D.visible v) = D.p j v := by
  simp [visible_apply,map_sum,D.pe,D.ps,mul_ite]

noncomputable def hidden : U →ₗ[ℝ] U := LinearMap.id - D.visible

theorem hidden_mem (v : U) : D.hidden v ∈ T.common := by
  rw [D.common]
  simp [hidden,x_visible,p_visible]

theorem hidden_fixed {v : U} (h : v ∈ T.common) : D.hidden v = v := by
  obtain ⟨x,p⟩ := (D.common _).mp h
  simp [hidden,visible_apply,x,p]

theorem expansion (v : U) :
    v = (∑ i, (D.x i v • D.e i + D.p i v • D.s i)) + D.hidden v := by
  rw [← visible_apply,hidden,LinearMap.sub_apply,LinearMap.id_apply,add_sub_cancel]

theorem vanish (i j k : ι) : T.T (D.e i) (D.e j) (D.e k) = 0 := by
  simp [D.tensor,D.pe]

theorem row (i : ι) (v w : U) :
    T.T (D.e i) v w = D.x i v * D.p i w - D.x i w * D.p i v := by
  simp [D.tensor,D.xe,ite_mul]

theorem last (i : ι) (v w : U) : T.T v w (D.s i) = D.x i v * D.x i w := by
  simp [D.tensor,D.xs,D.ps,mul_ite]

theorem definite (v w : U) : T.T v w D.d = ∑ i, D.x i v * D.x i w := by
  simp [D.tensor,D.xd,D.unit]

include D in
theorem seen (h : T.T ≠ 0) : Nonempty ι := by
  by_contra! hι
  apply h
  ext v w z
  simp [D.tensor]

end Diagonal

end Ordered

end QINilpotent.PaperI
