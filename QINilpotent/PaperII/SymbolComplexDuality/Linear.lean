module

public import QINilpotent.PaperII.SymbolComplexRelation.Theorem

/-! Bilinear extension of invariant real tensor metrics and the negative transpose automorphism. -/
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

theorem bar_bilinear (b : E →ₗ[ℝ] F →ₗ[ℝ] J) (x : Vec E) (y : Vec F) :
    bar (base₂ b x y) = base₂ b (bar x) (bar y) := by
  induction x using vec_induction with
  | real v => rw [base₂_inc,bar_inc,base₂_inc,bar_base]
  | add v w p t => rw [map_add,LinearMap.add_apply,bar_add,p,t,bar_add,map_add,LinearMap.add_apply]
  | mul s v p => rw [map_smul,LinearMap.smul_apply,bar_smul,p,bar_smul,map_smul,LinearMap.smul_apply]

namespace RealPair

variable (B : RealPair E)

theorem bil_bar (x : Vec E) : B.h (bar x) = B.bil x := by rw [h,bar_bar]

theorem bil_injective : Function.Injective B.bil := by
  intro x y e
  have t := B.h_injective (show B.h (bar x) = B.h (bar y) by rw [B.bil_bar,e,B.bil_bar])
  simpa only [bar_bar] using congrArg bar t

noncomputable def flat [FiniteDimensional ℝ E] : Vec E ≃ₗ[ℂ] Dual ℂ (Vec E) :=
  LinearEquiv.ofBijective B.bil ⟨B.bil_injective,fun l =>
    let ⟨x,h⟩ := B.h_onto l
    ⟨bar x,h⟩⟩

theorem flat_apply [FiniteDimensional ℝ E] (x : Vec E) : B.flat x = B.bil x := rfl

end RealPair

noncomputable abbrev transposeC (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] := base (adjR V)

theorem transposeC_inc (X : V →L[ℝ] V) : transposeC V (inc X) = inc (X†) := rfl

theorem transposeC_bar (X : Vec (V →L[ℝ] V)) : starOp (bar X) = transposeC V X := by
  rw [starOp,bar_bar]

theorem transposeC_transposeC (X : Vec (V →L[ℝ] V)) :
    transposeC V (transposeC V X) = X := by
  induction X using vec_induction with
  | real v => rw [transposeC_inc,transposeC_inc,ContinuousLinearMap.adjoint_adjoint]
  | add v w p t => rw [map_add,map_add,p,t]
  | mul s v p => rw [map_smul,map_smul,p]

theorem transposeC_comm (X Y : Vec (V →L[ℝ] V)) :
    transposeC V (comm V X Y) = comm V (transposeC V Y) (transposeC V X) := by
  rw [← transposeC_bar,comm,bar_bilinear,← comm,starOp_comm,transposeC_bar,transposeC_bar]

theorem transposeC_mem (h : ClosedGroup G₀) (p : PolarGroup G₀) (v : X' ∈ semisimpleC G₀) :
    transposeC V X' ∈ semisimpleC G₀ := by
  refine sub_induction (motive := fun Z => transposeC V Z ∈ semisimpleC G₀) v ?_ ?_ ?_
  · intro X m
    rw [transposeC_inc]
    exact mem_inc.mpr ((stable_alg h p).derived_stable m)
  · intro X Y a b
    rw [map_add]
    exact Submodule.add_mem _ a b
  intro t X a
  rw [map_smul]
  exact Submodule.smul_mem _ _ a

noncomputable abbrev negTranspose (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] := -transposeC V

theorem negTranspose_apply (X : Vec (V →L[ℝ] V)) : negTranspose V X = -transposeC V X := rfl

theorem negTranspose_negTranspose (X : Vec (V →L[ℝ] V)) : negTranspose V (negTranspose V X) = X := by
  rw [negTranspose_apply,negTranspose_apply,map_neg,transposeC_transposeC,neg_neg]

theorem negTranspose_injective : Function.Injective (negTranspose V) :=
  Function.LeftInverse.injective (g := negTranspose V) negTranspose_negTranspose

theorem negTranspose_comm (X Y : Vec (V →L[ℝ] V)) :
    negTranspose V (comm V X Y) = comm V (negTranspose V X) (negTranspose V Y) := by
  rw [negTranspose_apply,negTranspose_apply,negTranspose_apply,transposeC_comm,comm_skew,map_neg,
    map_neg,LinearMap.neg_apply]

theorem negTranspose_mem (h : ClosedGroup G₀) (p : PolarGroup G₀) (v : X' ∈ semisimpleC G₀) :
    negTranspose V X' ∈ semisimpleC G₀ :=
  Submodule.neg_mem _ (transposeC_mem h p v)

end SymbolComplex

end QINilpotent.PaperII
