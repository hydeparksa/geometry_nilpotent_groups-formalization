module

public import QINilpotent.PaperII.OmittedPair.Criterion

/-! The two opposite vectors and the transverse trace tests in null coordinates. -/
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

theorem commute (u v : U) : ⁅p.F u,p.F v⁆ = 0 := by
  change ⁅p.F u,s.wedge _ _⁆ = _
  rw [s.lie_wedge (p.low _),p.F_bottom,p.on_space,s.smul_wedge,s.wedge_self,smul_zero,zero_add]
  ext
  simp [Signs.wedge]

theorem paired (e : ‖u‖ = 1) : pairing ℝ I (p.F u) (p.R u) = 4 := by
  change (p.F u * s.wedge (p.E u) (ray t i 1)).trace = _
  rw [Signs.wedge,Matrix.mul_sub,s.mul_tensor,s.mul_tensor,p.F_top,p.on_space,
    Matrix.trace_sub,s.trace_tensor,s.trace_tensor,s.form_smul,p.product,
    real_inner_self_eq_norm_sq,e,one_pow,one_smul,p.cross]
  norm_num

omit [Fintype I] in
theorem ht_mem (s : Signs ℝ I) (t i : I) : height s t i ∈ s.skews := s.wedge_skew _ _

theorem vector_opposite : Tower.Opposite p.vector (s.block (ray t i (-1))) := by
  constructor
  · norm_num
  · change pairing ℝ _ (s.block _) (s.block _) ≠ 0
    rw [s.block_pairing,s.form_symm,p.cross]
    norm_num
  · intro u
    change ⁅pad (p.F u),s.block _⁆ = 0
    rw [s.pad_block (p.low _),p.F_bottom,map_zero]
  · intro u q
    change ⁅⁅pad (p.R u),pad (p.F u)⁆,s.block _⁆ = _
    rw [embed_lie,p.unit_pair q,s.pad_block (ht_mem s t i),p.ht_bottom,map_smul]
  · intro u v
    change ⁅pad (p.F u),pad (p.F v)⁆ = 0
    rw [embed_lie,p.commute,map_zero]
  intro u q
  change pairing ℝ _ (pad (p.F u)) (pad (p.R u)) ≠ 0
  rw [pairing_pad,p.paired q]
  norm_num

theorem quartic_opposite : Tower.Opposite p.quartic (s.tensor (ray t i (-1)) (ray t i (-1))) := by
  constructor
  · norm_num
  · change (s.tensor _ _ * s.tensor (ray t i 1) (ray t i 1)).trace ≠ 0
    rw [s.tensor_mul,Matrix.trace_smul,s.trace_tensor,s.form_symm (ray t i (-1)),p.cross]
    norm_num
  · intro u
    change ⁅p.F u,s.tensor _ _⁆ = 0
    rw [s.tensor_lie (p.low _),p.F_bottom]
    ext
    simp
  · intro u q
    change ⁅⁅p.R u,p.F u⁆,s.tensor _ _⁆ = _
    rw [p.unit_pair q,s.tensor_lie (ht_mem s t i),p.ht_bottom,s.smul_tensor,s.tensor_smul]
    module
  · exact p.commute
  intro u q
  exact ne_of_eq_of_ne (p.paired q) (by norm_num)

end Plane

end QINilpotent.PaperII.LightFrame
