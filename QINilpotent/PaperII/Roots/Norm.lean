module

public import QINilpotent.PaperII.Roots.Neutral

/-! The two identities in red:norm. For the second one only the single
raising operator transpose to the given lowering operator need kill the vector. -/
@[expose] public section
namespace QINilpotent.PaperII.Roots
open Module Filter Topology Set Metric Variation Adapted MatrixGroup
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}

theorem root_pairing (a : X ∈ rootSpace G T (-α)) (H : T) :
    tr (br (X†) X * H.val) = frob X X * α H := by
  rw [tr_br,br_skew X H.val,a.2 H,LinearMap.neg_apply,neg_smul,neg_neg,mul_smul_comm,
    map_smul,smul_eq_mul,mul_comm,frob_eq]

theorem Torus.root_commutator (t : Torus G T) (hg : ClosedGroup G) (p : PolarGroup G)
    (a : X ∈ rootSpace G T (-α)) : br (X†) X = frob X X • (sharp T α).val := by
  have b := root_bracket hg (t.adj_root hg p a) a
  rw [neg_add_cancel] at b
  have s : (br (X†) X)† = br (X†) X := by rw [br_adj,ContinuousLinearMap.adjoint_adjoint]
  have m := t.of_neutral b s
  change (⟨_,m⟩ : T).val = (frob X X • sharp T α).val
  apply congrArg Subtype.val
  apply flat_injective
  rw [map_smul,flat_sharp]
  ext H
  change frob (br (X†) X) H.val = frob X X * α H
  rw [frob_eq,s,root_pairing a]

theorem Torus.root_norm (t : Torus G T) (hg : ClosedGroup G) (p : PolarGroup G)
    (a : X ∈ rootSpace G T (-α)) (h : x ∈ hSpace T μ) (k : (X†) x = 0) :
    ‖X x‖^2 = frob X X * μ (sharp T α) * ‖x‖^2 := by
  have e := DFunLike.congr_fun (t.root_commutator hg p a) x
  change (X†) (X x) - X ((X†) x) = frob X X • (sharp T α).val x at e
  rw [k,map_zero,sub_zero,mem_hSpace.mp h,smul_smul] at e
  rw [← real_inner_self_eq_norm_sq,← ContinuousLinearMap.adjoint_inner_right,e,
    real_inner_smul_right,real_inner_self_eq_norm_sq]

end QINilpotent.PaperII.Roots
