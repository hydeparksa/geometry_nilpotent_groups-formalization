module

public import QINilpotent.PaperII.SimpleSystem.Quotient

/-! A simple system is specified by its root-space decomposition and the sign condition on root coordinates. Generation will follow. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra

variable {K ι L M N : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [LieRing M] [LieAlgebra K M] [LieRing N] [LieAlgebra K N]
    [DecidableEq ι] {A : Datum ι} {d e : ι → ℤ} {i j : ι} {x y : L}
namespace Chevalley
variable (s : Chevalley K A L)
variable [Fintype ι]

noncomputable def space (d : ι → ℤ) := ⨅ i, (ad K L (s.H i)).eigenspace (mark A i d : K)

theorem mem_space : x ∈ s.space d ↔ ∀ i, ⁅s.H i,x⁆ = (mark A i d : K) • x := by
  simp only [space,Submodule.mem_iInf,End.mem_eigenspace_iff,ad_apply]

structure IsBasis : Prop where
  regular : ∀ i, s.H i ≠ 0
  zero : s.space 0 ≤ s.torus
  signs : ∀ d, s.space d ≠ ⊥ → 0 ≤ d ∨ d ≤ 0
  spans : (⨆ d, s.space d) = ⊤

theorem swap_space (d : ι → ℤ) : s.swap.space (-d) = s.space d := by
  ext x
  rw [mem_space,mem_space]
  simp only [swap,neg_lie,mark_neg,Int.cast_neg,neg_smul,neg_inj]

omit [Fintype ι] in
theorem swap_generated : s.swap.generated = s.generated := by
  unfold generated
  rw [union_comm]
  rfl

theorem lowered (h : x ∈ s.space d) (i : ι) : ⁅s.Y i,x⁆ ∈ s.space (d - unit i) := by
  rw [mem_space] at h ⊢
  intro j
  rw [leibniz_lie,s.hy,h,neg_lie,smul_lie,lie_smul,sub_eq_add_neg,mark_add,mark_neg,
    mark_unit,Int.cast_add,Int.cast_neg,add_smul,neg_smul,add_comm]

end Chevalley

end QINilpotent.PaperII.Serre
