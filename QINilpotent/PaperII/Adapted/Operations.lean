module

public import QINilpotent.PaperII.Adapted.Smooth
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! Tensor products and orthogonal sums of representations preserve
the adjoint identity. -/
@[expose] public section
namespace QINilpotent.PaperII.Adapted
open Module Filter Topology Set Metric
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W]
    {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [FiniteDimensional ℝ Z] (ρ : Action V W) (σ : Action V Z)

open scoped TensorProduct

noncomputable def pureTensor : W →L[ℝ] Z →L[ℝ] (W ⊗[ℝ] Z) :=
  let g : W →ₗ[ℝ] Z →L[ℝ] (W ⊗[ℝ] Z) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp (TensorProduct.mk ℝ W Z)
  g.toContinuousLinearMap

noncomputable def Action.tensor : Action V (W ⊗[ℝ] Z) where
  act := {
    toFun A := TensorProduct.mapL (ρ.act A) (σ.act A)
    map_one' := by
      rw [map_one,map_one]
      exact TensorProduct.mapL_id_id
    map_mul' A B := by rw [map_mul,map_mul,TensorProduct.mapL_mul] }
  smooth := by
    change ContDiff ℝ ∞ fun A => TensorProduct.mapL (ρ.act A) (σ.act A)
    apply smooth_operators
    intro x
    induction x using TensorProduct.inductionOn with
    | add x y h k => simp only [map_add]; exact h.add k
    | tmul x y =>
      exact ((pureTensor (W := W) (Z := Z)).contDiff.comp
        (ρ.smooth.clm_apply (contDiff_const (c := x)))).clm_apply
          (σ.smooth.clm_apply (contDiff_const (c := y)))
  adj A := by
    change TensorProduct.mapL (ρ.act (A†)) (σ.act (A†)) =
      (TensorProduct.mapL (ρ.act A) (σ.act A))†
    rw [ρ.adj,σ.adj,TensorProduct.adjoint_mapL]

theorem Action.tensor_apply (A : V →L[ℝ] V) (x : W) (y : Z) :
    (ρ.tensor σ).act A (x ⊗ₜ[ℝ] y) = (ρ.act A x) ⊗ₜ[ℝ] (σ.act A y) := rfl

noncomputable def Action.plus : Action V (WithLp 2 (W × Z)) where
  act := {
    toFun A := ((WithLp.linearEquiv 2 ℝ (W × Z)).symm.toLinearMap.comp
      (((ρ.act A).toLinearMap.prodMap (σ.act A).toLinearMap).comp
        (WithLp.linearEquiv 2 ℝ (W × Z)).toLinearMap)).toContinuousLinearMap
    map_one' := by rw [map_one,map_one]; rfl
    map_mul' A B := by rw [map_mul,map_mul]; rfl }
  smooth := by
    apply smooth_operators
    intro x
    exact (WithLp.linearEquiv 2 ℝ (W × Z)).symm.toLinearMap.toContinuousLinearMap.contDiff.comp
      ((ρ.smooth.clm_apply (contDiff_const (c := x.fst))).prodMk
        (σ.smooth.clm_apply (contDiff_const (c := x.snd))))
  adj A := by
    apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
    intro x y
    change ⟪ρ.act (A†) x.fst,y.fst⟫ + ⟪σ.act (A†) x.snd,y.snd⟫ =
      ⟪x.fst,ρ.act A y.fst⟫ + ⟪x.snd,σ.act A y.snd⟫
    rw [ρ.adj,σ.adj,ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_left]

theorem Action.plus_apply (A : V →L[ℝ] V) (x : W) (y : Z) :
    (ρ.plus σ).act A (WithLp.toLp 2 (x,y)) = WithLp.toLp 2 (ρ.act A x,σ.act A y) := rfl

end QINilpotent.PaperII.Adapted
