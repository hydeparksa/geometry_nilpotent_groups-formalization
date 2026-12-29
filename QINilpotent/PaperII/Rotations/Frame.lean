module

public import QINilpotent.PaperII.DoubleWall.Centraliser
public import QINilpotent.PaperII.DoubleWall.Hamilton

/-! Paper II §12, mult:rotation. Use the root parameter metrics
without changing the norm instances inherited from the ambient
matrix space. A frame records the basis expansion used below. -/
@[expose] public section
namespace QINilpotent.PaperII.Rotations
open Module
open scoped RealInnerProductSpace InnerProduct

variable {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    {A B : Module.End ℝ U} {u v w : U}

structure Frame (U : Type*) [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U] where
  dot : U →ₗ[ℝ] U →ₗ[ℝ] ℝ
  symm : ∀ u v, dot u v = dot v u
  e : Fin (finrank ℝ U) → U
  unit : ∀ i, dot (e i) (e i) = 1
  total : ∀ u, ∑ i, dot (e i) u • e i = u

noncomputable def frame (b : InnerProductSpace.Core ℝ U) : Frame U := by
  let _ : InnerProductSpace.Core ℝ U := b
  let _ : NormedAddCommGroup U := InnerProductSpace.Core.toNormedAddCommGroup (cd:=b)
  let _ : InnerProductSpace ℝ U :=
    InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ U)
  let e := stdOrthonormalBasis ℝ U
  exact ⟨innerₗ U,fun u v => real_inner_comm v u,e,fun i =>
    (real_inner_self_eq_norm_sq _).trans (by rw [e.orthonormal.norm_eq_one i,one_pow]),
    e.sum_repr'⟩

variable (f : Frame U)

def Frame.skew : Submodule ℝ (Module.End ℝ U) where
  carrier := {A | ∀ u v, f.dot (A u) v = -f.dot u (A v)}
  zero_mem' := by intro u v; simp
  add_mem' := by
    intro A B h k u v
    rw [LinearMap.add_apply,map_add,LinearMap.add_apply,h u v,k u v,
      LinearMap.add_apply,map_add,neg_add]
  smul_mem' := by
    intro r A h u v
    rw [LinearMap.smul_apply,map_smul,LinearMap.smul_apply,h u v,
      LinearMap.smul_apply,map_smul,smul_neg]

theorem Frame.perp (h : A ∈ f.skew) (u : U) : f.dot u (A u) = 0 := by
  have t := h u u
  rw [f.symm (A u)] at t
  linarith

noncomputable def Frame.plane (u v : U) : Module.End ℝ U :=
  (f.dot u).smulRight v - (f.dot v).smulRight u

theorem Frame.plane_apply (u v w : U) :
    f.plane u v w = f.dot u w • v - f.dot v w • u := rfl

theorem Frame.plane_skew (u v : U) : f.plane u v ∈ f.skew := by
  intro x y
  simp only [Frame.plane_apply,map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,
    smul_eq_mul,f.symm x u,f.symm x v]
  ring

theorem Frame.planes (h : A ∈ f.skew) :
    ∑ i, f.plane (f.e i) (A (f.e i)) = (2 : ℝ) • A := by
  apply LinearMap.ext
  intro w
  have t := congrArg A (f.total w)
  rw [map_sum] at t
  simp only [map_smul] at t
  simp only [LinearMap.sum_apply,Frame.plane_apply,h _ w,neg_smul,sub_neg_eq_add,
    Finset.sum_add_distrib,t,f.total,LinearMap.add_apply,two_smul]

theorem Frame.test (S : Submodule ℝ (Module.End ℝ U))
    (h : ∀ u v, f.plane u v ∈ S) : f.skew ≤ S := by
  intro A a
  have e := S.sum_mem (t := Finset.univ) (fun i _ => h (f.e i) (A (f.e i)))
  rw [f.planes a] at e
  exact (S.smul_mem_iff (two_ne_zero : (2 : ℝ) ≠ 0)).mp e

end QINilpotent.PaperII.Rotations
