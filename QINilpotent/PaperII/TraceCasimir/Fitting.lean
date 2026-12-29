module

public import QINilpotent.PaperII.TraceCasimir.Operator

/-! A commuting operator of non-zero trace gives an equivariant projection onto a proper subspace containing its kernel. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    {F G : End K W} {x y : W}
attribute [local instance 100] LieRing.ofAssociativeRing

theorem power_kernel_stable (h : Commute F G)
    (m : x ∈ ⨆ n : ℕ, (F ^ n).ker) : G x ∈ ⨆ n : ℕ, (F ^ n).ker := by
  let S := ⨆ n : ℕ, (F ^ n).ker
  refine Submodule.iSup_induction _ (motive := fun v => G v ∈ S) m ?_
    (by rw [map_zero]; exact S.zero_mem) ?_
  · intro n u a
    apply Submodule.mem_iSup_of_mem n
    rw [LinearMap.mem_ker,← mul_apply_eq_comp,(h.pow_left n).eq,mul_apply_eq_comp,
      LinearMap.mem_ker.mp a,map_zero]
  · intro u v a b
    rw [map_add]; exact S.add_mem a b

theorem power_range_stable (h : Commute F G)
    (m : x ∈ ⨅ n : ℕ, (F ^ n).range) : G x ∈ ⨅ n : ℕ, (F ^ n).range := by
  rw [Submodule.mem_iInf] at m ⊢
  intro n
  obtain ⟨y,e⟩ := m n
  exact ⟨G y,by rw [← mul_apply_eq_comp,(h.pow_left n).eq,mul_apply_eq_comp,e]⟩

theorem fitting [FiniteDimensional K W] (h : LinearMap.trace K W F ≠ 0) :
    ∃ P : End K W, (∀ x, F x = 0 → P x = x) ∧ P.range ≠ ⊤ ∧
      ∀ G, Commute F G → Commute P G := by
  let S := ⨆ n : ℕ, (F ^ n).ker
  let U := ⨅ n : ℕ, (F ^ n).range
  have t : IsCompl S U := F.isCompl_iSup_ker_pow_iInf_range_pow
  let P := S.projection U t
  refine ⟨P,?_,?_,?_⟩
  · intro x e
    apply Submodule.projection_apply_of_mem_left
    exact Submodule.mem_iSup_of_mem 1 (by rwa [LinearMap.mem_ker,pow_one])
  · intro e
    have g : S = ⊤ := by
      apply top_unique
      intro x _
      obtain ⟨y,rfl⟩ := LinearMap.range_eq_top.mp e x
      exact Submodule.projection_apply_mem _ _
    obtain ⟨n,k⟩ := F.eventually_iSup_ker_pow_eq.exists
    have r : IsNilpotent F := ⟨n,LinearMap.ker_eq_top.mp (k.symm.trans g)⟩
    exact h (isNilpotent_iff_eq_zero.mp (LinearMap.isNilpotent_trace_of_isNilpotent r))
  · intro G c
    apply LinearMap.ext
    intro x
    obtain ⟨y,a,z,b,rfl⟩ := Submodule.mem_sup.mp (show x ∈ S ⊔ U by rw [t.sup_eq_top]; trivial)
    change P (G (y+z)) = G (P (y+z))
    rw [map_add,map_add,map_add P,Submodule.projection_apply_of_mem_left t a,
      Submodule.projection_apply_of_mem_right t b,Submodule.projection_apply_of_mem_left t
        (power_kernel_stable c a),Submodule.projection_apply_of_mem_right t (power_range_stable c b),
      add_zero,add_zero]

end QINilpotent.PaperII.Serre
