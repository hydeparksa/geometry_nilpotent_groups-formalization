module

public import QINilpotent.PaperII.LightTrace.Opposite

/-! Only the highest vector, one transverse vector and the coroot enter the two vector cycles. -/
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

theorem ht_raise (u : U) : ⁅height s t i,p.R u⁆ = (2:ℝ) • p.R u := by
  change ⁅_,s.wedge _ _⁆ = _
  rw [s.lie_wedge (ht_mem s t i),p.ht_space,p.ht_top,s.wedge_smul]
  have z : s.wedge 0 (ray t i 1) = 0 := by ext; simp [Signs.wedge]
  rw [z,zero_add]
  rfl

theorem first_bracket (u : U) : ⁅p.vector.p,s.block (p.E u)⁆ = (-1:ℝ) • p.vector.R u := by
  change ⁅s.block (ray t i 1),s.block _⁆ = (-1:ℝ) • pad (p.R u)
  rw [s.block_block,s.wedge_swap,map_neg,neg_one_smul]
  rfl

theorem first_double (u : U) : ⁅p.vector.p,⁅p.vector.p,s.block (p.E u)⁆⁆ = 0 := by
  rw [p.first_bracket,lie_smul,← lie_skew p.vector.p,p.vector.kill,neg_zero,smul_zero]

theorem on_highest : ⁅p.vector.p,pad (height s t i)⁆ = (-2:ℝ) • p.vector.p := by
  change ⁅s.block (ray t i 1),pad _⁆ = _
  rw [← lie_skew (s.block _),s.pad_block (ht_mem _ _ _),p.ht_top,map_smul,neg_smul]
  rfl

theorem on_transverse (u : U) : ⁅s.block (p.E u),pad (height s t i)⁆ = 0 := by
  rw [← lie_skew (s.block _),s.pad_block (ht_mem _ _ _),p.ht_space,map_zero,neg_zero]

theorem after_height (u : U) :
    ⁅⁅p.vector.p,s.block (p.E u)⁆,pad (height s t i)⁆ = (2:ℝ) • p.vector.R u := by
  rw [p.first_bracket,neg_one_smul,neg_lie,lie_skew]
  change ⁅pad _,pad (p.R u)⁆ = _
  rw [embed_lie,p.ht_raise,map_smul]
  rfl

theorem after_transverse (q : ‖u‖ = 1) :
    ⁅⁅p.vector.p,s.block (p.E u)⁆,s.block (p.E u)⁆ = (-1:ℝ) • p.vector.p := by
  rw [p.first_bracket,smul_lie]
  change (-1:ℝ) • ⁅pad (p.R u),s.block _⁆ = _
  rw [s.pad_block (p.high _),p.on_space,real_inner_self_eq_norm_sq,q,one_pow,one_smul]
  rfl

end Plane

end QINilpotent.PaperII.LightFrame
