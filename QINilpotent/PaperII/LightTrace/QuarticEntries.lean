module

public import QINilpotent.PaperII.LightTrace.Traceless

/-! The four non-zero entries for the quartic test. No dimension-dependent factors survive in the brackets. -/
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

theorem mixed_bottom (u : U) : ⁅p.quartic.p,p.sym (-1) u⁆ = (-2:ℝ) • p.quartic.R u := by
  change ⁅s.tensor (ray t i 1) (ray t i 1),p.sym (-1) u⁆ =
    (-2:ℝ) • s.wedge (p.E u) (ray t i 1)
  have e : s.form (ray t i (-1)) (ray t i 1) = -2 :=
    (s.form_symm _ _).trans p.cross
  simp only [sym,Ring.lie_def,Matrix.mul_add,Matrix.add_mul,s.tensor_mul,e,p.cross,
    p.perp,p.perp',zero_smul,add_zero,zero_add,Signs.wedge,smul_sub]

theorem mixed_centred (e : ‖u‖ = 1) : ⁅p.sym 1 u,p.centred u⁆ = (1:ℝ) • p.quartic.R u := by
  rw [centred,lie_sub,lie_smul,Ring.lie_def _ 1,mul_one,one_mul,sub_self,smul_zero,
    sub_zero,one_smul]
  change ⁅p.sym 1 u,_⁆ = s.wedge (p.E u) (ray t i 1)
  simp only [sym,Ring.lie_def,Matrix.mul_add,Matrix.add_mul,s.tensor_mul,p.product,
    real_inner_self_eq_norm_sq,e,one_pow,p.perp,p.perp',zero_smul,add_zero,zero_add,
    Signs.wedge,one_smul]

theorem top_height : ⁅p.quartic.p,height s t i⁆ = (-4:ℝ) • p.quartic.p := by
  change ⁅s.tensor (ray t i 1) (ray t i 1),height s t i⁆ =
    (-4:ℝ) • s.tensor (ray t i 1) (ray t i 1)
  rw [← lie_skew (s.tensor _ _),s.tensor_lie (ht_mem _ _ _),p.ht_top,s.smul_tensor,s.tensor_smul]
  module

theorem mixed_raise (e : ‖u‖ = 1) : ⁅p.sym 1 u,p.R u⁆ = (-2:ℝ) • p.quartic.p := by
  change ⁅p.sym 1 u,p.R u⁆ = (-2:ℝ) • s.tensor (ray t i 1) (ray t i 1)
  rw [← lie_skew (p.sym _ _),sym,lie_add,s.tensor_lie (p.high _),s.tensor_lie (p.high _),
    p.R_top,p.on_space,real_inner_self_eq_norm_sq,e,one_pow,one_smul]
  ext
  simp
  ring

end Plane

end QINilpotent.PaperII.LightFrame
