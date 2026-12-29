module

public import QINilpotent.PaperII.SymbolComplexCartan.Skew

/-! Adjoining imaginary compact directions to the derived part of a split torus. -/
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
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {X B P : V →L[ℝ] V}
variable {x' y' : Vec L} {u' v' : Vec V} {C' : Vec (Chain L n)} {B' : Vec (Chain L (n+1))}
    {α : Dual ℂ (Vec L)} {ξ : Dual ℂ (Vec V)}
variable {E J : Type*} [AddCommMonoid E] [Module ℝ E] [Module.Finite ℝ E]
    [AddCommMonoid J] [Module ℝ J] [Module.Finite ℝ J]
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {G₀ : Subgroup (V ≃ₗ[ℝ] V)} {u₀ : (V →L[ℝ] V) → End ℝ E}
    {X' Y' : Vec (V →L[ℝ] V)}
variable {ι : Type*} {σ θ κ δ ν μ : ι → ℝ}
variable {K : ChamberC H ι} {ρ : Dual ℂ (Vec V)} {R : Cohomology H n q M}
variable {T U : Submodule ℝ (V →L[ℝ] V)} {Y : T}
    {χ ψ : T →ₗ[ℝ] ℝ}
variable (t : Torus G₀ T) (s : CompactTorus G₀ T U) (cl : ClosedGroup G₀) (pol : PolarGroup G₀)

noncomputable abbrev slice (G : Subgroup (V ≃ₗ[ℝ] V)) (T : Submodule ℝ (V →L[ℝ] V)) :=
  T ⊓ derived (alg G)

noncomputable abbrev Axes (G : Subgroup (V ≃ₗ[ℝ] V)) (T U : Submodule ℝ (V →L[ℝ] V)) :=
  (slice G T) × U

noncomputable def axisMap (G : Subgroup (V ≃ₗ[ℝ] V)) (T U : Submodule ℝ (V →L[ℝ] V)) :
    Axes G T U →ₗ[ℝ] Vec (V →L[ℝ] V) where
  toFun x := inc x.1.val + Complex.I • inc x.2.val
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,map_add,smul_add]
    abel
  map_smul' r x := by
    simp only [Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul,map_smul,smul_add,RingHom.id_apply]
    rw [smul_comm Complex.I r]

theorem axis_apply (x : Axes G₀ T U) :
    axisMap G₀ T U x = inc x.1.val + Complex.I • inc x.2.val := rfl

theorem axis_split (X : slice G₀ T) :
    axisMap G₀ T U (X,0) = inc X.val := by rw [axis_apply]; simp

theorem axis_compact (Z : U) :
    axisMap G₀ T U (0,Z) = Complex.I • inc Z.val := by rw [axis_apply]; simp

include s in
theorem axis_mem (x : Axes G₀ T U) : axisMap G₀ T U x ∈ semisimpleC G₀ := by
  rw [axis_apply]
  exact Submodule.add_mem _ (mem_inc.mpr x.1.property.2)
    (Submodule.smul_mem _ _ (mem_inc.mpr (s.le x.2.property)))

include t s in
theorem axis_hermitian (x : Axes G₀ T U) : starOp (axisMap G₀ T U x) = axisMap G₀ T U x := by
  rw [axis_apply,starOp_add,starOp_smul,starOp_inc,starOp_inc,t.sym x.1.property.1,
    s.skew x.2.property,Complex.conj_I,map_neg,neg_smul,smul_neg,neg_neg]

include t s in
theorem axis_commute (x y : Axes G₀ T U) :
    comm V (axisMap G₀ T U x) (axisMap G₀ T U y) = 0 := by
  have z : br x.1.val y.2.val = 0 := by rw [br_skew,s.split y.2.property x.1.property.1,neg_zero]
  simp only [axis_apply,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,comm_inc,
    t.comm x.1.property.1 y.1.property.1,z,s.split x.2.property y.1.property.1,
    s.comm x.2.property y.2.property,map_zero,smul_zero,add_zero]

theorem axis_diagonal (H : Stratified e D i c) (t : Torus (fullGroup H.horizontal) T)
    (s : CompactTorus (fullGroup H.horizontal) T U) :
    Diagonal (fun x => dv H (axisMap (fullGroup H.horizontal) T U x)) := by
  apply (euclid V).diagonal
  · intro x u v
    rw [dv_adj H,axis_hermitian t s]
  intro x y v
  have d := (diffV _).leibnizC (mem_algebra (closed_full H) (axis_mem s x))
    (mem_algebra (closed_full H) (axis_mem s y)) v
  rw [axis_commute t s,map_zero,LinearMap.zero_apply,add_zero] at d
  exact d

end SymbolComplex

end QINilpotent.PaperII
