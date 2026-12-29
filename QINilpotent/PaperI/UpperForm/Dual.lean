module

public import QINilpotent.PaperI.UpperTwo.Isotropic

/-! The linear readings on an alternating subspace. The annihilator calculation also works for the empty list. -/
@[expose] public section
namespace QINilpotent.PaperI.Upper
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Ordered
open scoped RealInnerProductSpace

variable {U : Type*} [AddCommGroup U] [Module ℝ U]
    {F : Submodule ℝ U → Submodule ℝ U} {S : Submodule ℝ U} {τ : U →ₗ[ℝ] Dual ℝ U}
variable {C J : Submodule ℝ U} {l : Dual ℝ U}

noncomputable def rows (τ : U →ₗ[ℝ] Dual ℝ U) (J : Submodule ℝ U) :=
  J.map τ.flip

theorem dual_orth : (rows τ J).dualCoannihilator = orth τ J := by
  ext x
  rw [Submodule.mem_dualCoannihilator,mem_orth]
  constructor
  · exact fun h y hy => h _ ⟨y,hy,rfl⟩
  rintro h _ ⟨y,hy,rfl⟩
  exact h y hy

theorem read_exists [FiniteDimensional ℝ U] (h : C ⊓ orth τ J ≤ LinearMap.ker l) :
    ∃ j ∈ J, ∀ x ∈ C, l x = τ x j := by
  have he : (C.dualAnnihilator ⊔ rows τ J).dualCoannihilator = C ⊓ orth τ J := by
    rw [Submodule.dualCoannihilator_sup_eq,dual_orth,Subspace.dualAnnihilator_dualCoannihilator_eq]
  have hl : l ∈ C.dualAnnihilator ⊔ rows τ J := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq
      (W := C.dualAnnihilator ⊔ rows τ J),he]
    exact (Submodule.mem_dualAnnihilator _).mpr fun _ hx => h hx
  obtain ⟨p,hp,_,⟨j,hj,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hl
  refine ⟨j,hj,fun x hx => ?_⟩
  rw [LinearMap.add_apply,(Submodule.mem_dualAnnihilator _).mp hp x hx,zero_add]
  rfl

end QINilpotent.PaperI.Upper
