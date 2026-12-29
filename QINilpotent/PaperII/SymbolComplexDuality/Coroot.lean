module

public import QINilpotent.PaperII.SymbolComplexDuality.Positive

/-! Negative transpose preserves the trace metric and the normalisation of coroots. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex
open SymbolTest Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped TensorProduct ComplexConjugate RealInnerProductSpace InnerProduct ContDiff

universe uv
variable {G L : Type*} {V : Type uv} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {n j k r q : ℕ}
    {x y : L} {u v : V} {C : Chain L n} {B : Chain L (n+1)}
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {X Y : V →L[ℝ] V}
variable {x' y' : Vec L} {u' v' : Vec V} {C' : Vec (Chain L n)} {B' : Vec (Chain L (n+1))}
    {α : Dual ℂ (Vec L)} {ξ : Dual ℂ (Vec V)}
variable {E F J : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [AddCommGroup J] [Module ℝ J]
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {G₀ : Subgroup (V ≃ₗ[ℝ] V)} {u₀ : (V →L[ℝ] V) → End ℝ E}
    {X' Y' : Vec (V →L[ℝ] V)}
variable {ι : Type*} {σ θ κ δ ν μ : ι → ℝ}
variable {K : ChamberC H ι} {ρ : Dual ℂ (Vec V)} {R : Cohomology H n q M}

theorem negTranspose_star (X : Vec (V →L[ℝ] V)) :
    starOp (negTranspose V X) = negTranspose V (starOp X) := by
  rw [negTranspose_apply,← neg_one_smul ℂ,starOp_smul,map_neg,map_one,neg_one_smul,
    negTranspose_apply,starOp,starOp,transposeC,bar_base]

namespace ChamberC

theorem transport_hermitian (p : PolarGroup (fullGroup H.horizontal)) (h : K.Hermitian) :
    (K.transport p).Hermitian := by
  intro i
  rw [transport_axis,negTranspose_star,h]

theorem norm2_negTranspose (X : Vec (V →L[ℝ] V)) :
    norm2 (negTranspose V X) = norm2 X := by
  rw [norm2,norm2,RealPair.h_self,RealPair.h_self,negTranspose_apply,transposeC]
  simp only [map_neg,neg_neg,LinearMap.neg_apply,re_base,im_base]
  change ((frob ((re X)†) ((re X)†) + frob ((im X)†) ((im X)†) : ℝ) : ℂ).re = _
  rw [frob_adj,frob_adj]
  rfl

theorem rootH_negTranspose (X : Vec (V →L[ℝ] V)) :
    rootH (negTranspose V X) = negTranspose V (rootH X) := by
  rw [rootH,rootH,norm2_negTranspose,map_smul,negTranspose_comm,negTranspose_star]

theorem coroot_negTranspose (X : Vec (V →L[ℝ] V)) :
    coroot (negTranspose V X) = negTranspose V (coroot X) := by
  rw [coroot,coroot,rootH_negTranspose,norm2_negTranspose,map_smul]

end ChamberC

end SymbolComplex

end QINilpotent.PaperII
