module

public import QINilpotent.PaperII.SymbolCohomologyInverse.Transport

/-! The bilinear identification between the relations and second cohomology under inverse pullback. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex.Cohom
open SymbolTest Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped TensorProduct ComplexConjugate RealInnerProductSpace InnerProduct ContDiff

universe uv
variable {G L : Type*} {V : Type uv} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {n j k q : ℕ}
    {α : Dual ℂ (Vec L)} {ρ : Dual ℂ (Vec V)} {x y : Vec L} {u : Vec V}
    {B : Vec (Chain L (n+1))} {C : Vec (Chain L (n+2))} {Z : Vec (Chain L n)}
variable {X Y : Vec (V →L[ℝ] V)} {r : ℂ}
    {ι : Type*} {K : ChamberC H ι} {μ θ δ : ι → ℝ}
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {R : Cohomology H n q M} {P : Gauge H n}
variable {S : Submodule ℂ (Classes H 0 n q)} {A : V →L[ℝ] V} {l : Dual ℂ (Vec M)}

variable {z : Classes H 0 n q}
namespace Inverse

theorem actM_bil (R : Cohomology H n q M) (A : V →L[ℝ] V) (x y : Vec M) :
    (euclid M).flat (base (actM R.ρ (A†)) x) y = (euclid M).flat x (base (actM R.ρ A) y) := by
  induction x using vec_induction with
  | add v w p t => simp only [map_add,LinearMap.add_apply,p,t]
  | mul s v p => simp only [map_smul,LinearMap.smul_apply,p]
  | real v =>
    induction y using vec_induction with
    | add z t p b => simp only [map_add,p,b]
    | mul s z p => simp only [map_smul,p]
    | real w =>
      rw [base_inc,base_inc,RealPair.flat_apply,RealPair.flat_apply,RealPair.bil_inc,
        RealPair.bil_inc,actM,R.ρ.adj]
      exact congrArg Complex.ofReal (ContinuousLinearMap.adjoint_inner_left (R.ρ.act A) w v)

theorem pull_tensor (R : Cohomology H n q M) (P : Gauge H n)
    (a : fullGroup H.horizontal) (v : Vec M) :
    pull a n q (tensor R P v) =
      tensor R P (base (actM R.ρ ((operator (a⁻¹).val)†)) v) := by
  rw [tensor_apply,pull_realise,tensor_apply]
  apply congrArg (realise R P)
  exact LinearMap.ext (fun y => (actM_bil R _ _ y).symm)

section
variable (K₀ : ChamberC H ι) (R₀ : Cohomology H 1 q M) (P₀ : Gauge H 1)
    (p : PolarGroup (fullGroup H.horizontal))

noncomputable def relations : Presentation.Relations H q ≃ₗ[ℂ] Classes H 0 1 q :=
  (Presentation.hopf K₀ R₀ P₀).trans (tensor R₀ P₀)

theorem relations_axis (j : ι) (z : Presentation.Relations H q) :
    axis (K₀.transport p) 1 q j (relations K₀ R₀ P₀ z) =
      relations K₀ R₀ P₀ (Presentation.axis K₀ q j z) := by
  rw [relations,LinearEquiv.trans_apply,axis_tensor,LinearEquiv.trans_apply,Presentation.axis,
    Presentation.hopf_action]

theorem relations_action (m : X ∈ semisimpleC (fullGroup H.horizontal))
    (z : Presentation.Relations H q) :
    dAct (mem_algebra (closed_full H) (negTranspose_mem (closed_full H) p m)) 1 q
      (relations K₀ R₀ P₀ z) =
      relations K₀ R₀ P₀ (Presentation.relAction H q (mem_algebra (closed_full H) m) z) := by
  rw [relations,LinearEquiv.trans_apply,dAct_tensor,negTranspose_negTranspose,
    LinearEquiv.trans_apply,Presentation.hopf_action]

theorem relations_pull (a : fullGroup H.horizontal) (z : Presentation.Relations H q) :
    pull a 1 q (relations K₀ R₀ P₀ z) =
      relations K₀ R₀ P₀ (Presentation.change (p.transpose (a⁻¹).property) q z) := by
  rw [relations,LinearEquiv.trans_apply,pull_tensor,LinearEquiv.trans_apply,Presentation.hopf_group]

end

end Inverse

end SymbolComplex.Cohom

end QINilpotent.PaperII
