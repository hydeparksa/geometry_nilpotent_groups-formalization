module

public import QINilpotent.PaperII.SymbolComplexVector.Maps

/-! Real and imaginary coordinates identify complexified submodules and kernels. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex
open SymbolTest
open scoped TensorProduct

variable {E F J : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]
    [AddCommMonoid J] [Module ℝ J]
    {M : Type*} [AddCommGroup M] [Module ℂ M] [Module ℝ M] [IsScalarTower ℝ ℂ M]

variable {P : Submodule ℝ E} {Q : Submodule ℝ F} {S : Submodule ℝ J} {x : Vec E} {y : Vec F}

theorem mem_base {P : Submodule ℝ E} :
    x ∈ P.baseChange ℂ ↔ re x ∈ P ∧ im x ∈ P := by
  constructor
  · rintro ⟨z,rfl⟩
    change re (base P.subtype z) ∈ P ∧ im (base P.subtype z) ∈ P
    rw [re_base,im_base]
    exact ⟨(re z).property,(im z).property⟩
  rintro ⟨u,v⟩
  rw [← expansion x]
  exact Submodule.add_mem _ (Submodule.tmul_mem_baseChange_of_mem 1 u)
    (Submodule.smul_mem _ _ (Submodule.tmul_mem_baseChange_of_mem 1 v))

theorem mem_inc {u : E} : inc u ∈ P.baseChange ℂ ↔ u ∈ P := by
  rw [mem_base,re_inc,im_inc]
  exact and_iff_left P.zero_mem

theorem mem_map {f : E →ₗ[ℝ] F} (a : ∀ ⦃u⦄, u ∈ P → f u ∈ Q) (h : x ∈ P.baseChange ℂ) :
    base f x ∈ Q.baseChange ℂ := by
  rw [mem_base,re_base,im_base]
  exact ⟨a (mem_base.mp h).1,a (mem_base.mp h).2⟩

theorem sub_induction {motive : Vec E → Prop} (h : x ∈ P.baseChange ℂ)
    (real : ∀ u ∈ P, motive (inc u))
    (add : ∀ a b, motive a → motive b → motive (a+b))
    (mul : ∀ (r : ℂ) a, motive a → motive (r • a)) : motive x := by
  rw [← expansion x]
  exact add _ _ (real _ (mem_base.mp h).1) (mul _ _ (real _ (mem_base.mp h).2))

theorem mem_map₂ {b : E →ₗ[ℝ] F →ₗ[ℝ] J} (a : ∀ ⦃u v⦄, u ∈ P → v ∈ Q → b u v ∈ S)
    (h : x ∈ P.baseChange ℂ) (k : y ∈ Q.baseChange ℂ) : base₂ b x y ∈ S.baseChange ℂ := by
  refine sub_induction (motive := fun z => base₂ b z y ∈ S.baseChange ℂ) h ?_ ?_ ?_
  · intro u c
    rw [base₂_inc]
    exact mem_map (fun _ m => a c m) k
  · intro z w c d
    rw [map_add,LinearMap.add_apply]; exact Submodule.add_mem _ c d
  · intro t z c
    rw [map_smul,LinearMap.smul_apply]; exact Submodule.smul_mem _ _ c

theorem base_ker {f : E →ₗ[ℝ] F} :
    base f x = 0 ↔ f (re x) = 0 ∧ f (im x) = 0 := by
  constructor
  · intro h
    rw [← re_base,← im_base,h,map_zero,map_zero]
    exact ⟨rfl,rfl⟩
  rintro ⟨a,b⟩
  exact coordinates (by rw [re_base,a,map_zero]) (by rw [im_base,b,map_zero])

theorem base_fix {f : End ℝ E} :
    base f x = x ↔ f (re x) = re x ∧ f (im x) = im x := by
  constructor
  · intro h
    rw [← re_base,← im_base,h]
    exact ⟨rfl,rfl⟩
  rintro ⟨a,b⟩
  exact coordinates (by rw [re_base,a]) (by rw [im_base,b])

end SymbolComplex

end QINilpotent.PaperII
