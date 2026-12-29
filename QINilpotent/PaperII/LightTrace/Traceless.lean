module

public import QINilpotent.PaperII.LightTrace.Opposite

/-! Mixed symmetric tensors and a rank-one projector corrected by its scalar part. -/
@[expose] public section
namespace QINilpotent.PaperII.LightFrame
open Module Set LieAlgebra
open Matrix OrthogonalModel RankOne
open scoped RealInnerProductSpace

variable {I U : Type*} [DecidableEq I] [Fintype I] [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] {s : Signs ℝ I} {t i j : I}
    {X Y : Matrix I I ℝ} {a b : I → ℝ} {u v w : U} {r : ℝ}
attribute [local instance 100] LieRing.ofAssociativeRing
namespace Plane
variable (p : Plane s t i U)

noncomputable def sym (r : ℝ) (u : U) :=
  s.tensor (ray t i r) (p.E u) + s.tensor (p.E u) (ray t i r)

noncomputable def centred (u : U) :=
  s.tensor (p.E u) (p.E u) - (Fintype.card I : ℝ)⁻¹ • (1 : Matrix I I ℝ)

theorem sym_mem (r : ℝ) (u : U) : p.sym r u ∈ s.traceless := by
  apply s.mem_traceless.mpr
  rw [sym,map_add,s.reflect_tensor,s.reflect_tensor,Matrix.trace_add,s.trace_tensor,
    s.trace_tensor,p.perp,p.perp',add_zero,add_comm]
  exact ⟨rfl,rfl⟩

theorem centred_mem (v : ‖u‖ = 1) : p.centred u ∈ s.traceless := by
  have g : s.reflect 1 = 1 := by
    ext j k
    by_cases h : j = k
    · subst k
      simp
    simp [h,Ne.symm h]
  have z : (Fintype.card I : ℝ) ≠ 0 := by
    exact_mod_cast (show Fintype.card I ≠ 0 by have := p.dimension; omega)
  apply s.mem_traceless.mpr
  rw [centred,map_sub,map_smul,s.reflect_tensor,g,Matrix.trace_sub,s.trace_tensor,
    Matrix.trace_smul,Matrix.trace_one,p.product,real_inner_self_eq_norm_sq,v,one_pow,
    smul_eq_mul,inv_mul_cancel₀ z,sub_self]
  exact ⟨rfl,rfl⟩

theorem sym_top (u : U) : ⁅p.quartic.p,p.sym 1 u⁆ = 0 := by
  change ⁅s.tensor (ray t i 1) (ray t i 1),p.sym 1 u⁆ = 0
  simp only [sym,Ring.lie_def,Matrix.mul_add,Matrix.add_mul,s.tensor_mul,p.null,
    p.perp,p.perp',zero_smul,add_zero,sub_zero]

theorem centred_top (u : U) : ⁅p.quartic.p,p.centred u⁆ = 0 := by
  change ⁅s.tensor (ray t i 1) (ray t i 1),p.centred u⁆ = 0
  rw [centred,lie_sub,lie_smul,Ring.lie_def _ 1,mul_one,one_mul,sub_self,smul_zero,sub_zero]
  simp only [Ring.lie_def,s.tensor_mul,p.perp,p.perp',zero_smul,sub_zero]

end Plane

end QINilpotent.PaperII.LightFrame
