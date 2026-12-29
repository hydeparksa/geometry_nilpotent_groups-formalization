module

public import QINilpotent.PaperII.LightFrame.Operators

/-! The commutator is the sum of a coroot and a transverse rotation. Its next bracket is again a lowering. -/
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

theorem pair (u v : U) :
    ⁅p.R u,p.F v⁆ = ⟪u,v⟫ • height s t i + (2:ℝ) • s.wedge (p.E v) (p.E u) := by
  change ⁅p.R u,s.wedge _ _⁆ = _
  rw [s.lie_wedge (p.high u),p.R_bottom,p.on_space,s.smul_wedge,s.wedge_smul]
  rfl

theorem unit_pair (m : ‖u‖ = 1) : ⁅p.R u,p.F u⁆ = height s t i := by
  rw [p.pair,real_inner_self_eq_norm_sq,m,one_pow,one_smul,s.wedge_self,smul_zero,add_zero]

theorem pair_top (u v : U) :
    ⁅p.R u,p.F v⁆ *ᵥ ray t i 1 = (⟪u,v⟫ * 2) • ray t i 1 := by
  rw [p.pair,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,p.ht_top,s.wedge_apply,
    p.perp',p.perp',zero_smul,zero_smul,sub_zero,smul_zero,add_zero,mul_smul]

theorem pair_bottom (u v : U) :
    ⁅p.R u,p.F v⁆ *ᵥ ray t i (-1) = -(2 * ⟪u,v⟫) • ray t i (-1) := by
  rw [p.pair,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,p.ht_bottom,s.wedge_apply,
    p.perp',p.perp',zero_smul,zero_smul,sub_zero,smul_zero,add_zero]
  module

theorem pair_space (u v w : U) :
    ⁅p.R u,p.F v⁆ *ᵥ p.E w = p.E (Koszul.spin u v w) := by
  rw [p.pair,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,p.ht_space,smul_zero,
    zero_add,s.wedge_apply,p.product,p.product,Koszul.spin,map_smul,map_sub,map_smul,map_smul]

theorem mixed (u v w : U) :
    ⁅⁅p.R u,p.F v⁆,p.F w⁆ = p.F (mixedParameter u v w) := by
  change ⁅⁅p.R u,p.F v⁆,s.wedge _ _⁆ = _
  rw [s.lie_wedge (s.kk (p.high u) (p.low v)),p.pair_space,p.pair_bottom,s.wedge_smul,
    mixedParameter,map_sub,map_smul,neg_smul,← sub_eq_add_neg]
  rfl

end Plane

end QINilpotent.PaperII.LightFrame
