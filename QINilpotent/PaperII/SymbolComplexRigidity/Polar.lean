module

public import QINilpotent.PaperII.SymbolComplexRoots.Data
public import QINilpotent.PaperII.Adapted.Stabiliser

/-! Transpose stability of the full Carnot automorphism group gives stability under polar powers. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex
open SymbolTest Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped TensorProduct RealInnerProductSpace InnerProduct ContDiff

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
variable {E J : Type*} [AddCommMonoid E] [Module ℝ E] [Module.Finite ℝ E]
    [AddCommMonoid J] [Module ℝ J] [Module.Finite ℝ J]
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {G₀ : Subgroup (V ≃ₗ[ℝ] V)} {u₀ : (V →L[ℝ] V) → End ℝ E}
    {X' Y' : Vec (V →L[ℝ] V)}
variable {ι : Type*} {σ θ κ δ ν μ : ι → ℝ}
variable {K : ChamberC H ι} {ρ : Dual ℂ (Vec V)} {R : Cohomology H n q M}

theorem flow_eigen_all (s : X† = X) {a : ℝ} (p : flow X 1 v = a • v) (t : ℝ) :
    flow X t v = Real.exp (t * Real.log a) • v := by
  obtain ⟨b,w,eq⟩ := symmetric_basis s
  apply b.repr.injective
  ext j
  have z (r : ℝ) : ⟪b j,flow X r v⟫ = Real.exp (r * w j) * ⟪b j,v⟫ := by
    have d : X (b j) = w j • b j := by rw [eq,Adapted.diagonal_apply]
    rw [← ContinuousLinearMap.adjoint_inner_left,flow_adjoint s,flow_eigen d,real_inner_smul_left]
  rw [OrthonormalBasis.repr_apply_apply,OrthonormalBasis.repr_apply_apply,z,
    real_inner_smul_right]
  by_cases u : ⟪b j,v⟫ = 0
  · rw [u,mul_zero,mul_zero]
  have k := z 1
  rw [p,real_inner_smul_right,one_mul] at k
  rw [mul_right_cancel₀ u k,Real.log_exp]

theorem line_powers (σ : Action V M) (s : X† = X) {p : M}
    (l : σ.Line p (flow X 1)) (t : ℝ) : σ.Line p (flow X t) := by
  let R := ofAction (⊤ : Subgroup (V ≃ₗ[ℝ] V)) σ
  have ck : ClosedGroup (⊤ : Subgroup (V ≃ₗ[ℝ] V)) := by
    intro A _ h
    obtain ⟨a,rfl⟩ := as_operator h
    exact mem_operators.mpr (Subgroup.mem_top _)
  have m : X ∈ alg (⊤ : Subgroup (V ≃ₗ[ℝ] V)) := by
    apply mem_alg
    intro t
    obtain ⟨a,e⟩ := flow_equiv X t
    exact ⟨a,Subgroup.mem_top _,e⟩
  have d : (R.d X)† = R.d X := by rw [← R.d_adj,s]
  obtain ⟨r,h⟩ := l
  change R.act (flow X 1) p = _ at h
  rw [R.line ck m] at h
  refine ⟨Real.exp (t * Real.log r),?_⟩
  change R.act (flow X t) p = _
  rw [R.line ck m]
  exact flow_eigen_all d h _

def TransposeStable (H : Stratified e D i c) :=
  ∀ a ∈ fullGroup H.horizontal, (operator a)† ∈ operators (fullGroup H.horizontal)

theorem TransposeStable.polar (h : TransposeStable H) : PolarGroup (fullGroup H.horizontal) := by
  obtain ⟨W,ng,ip,fd,σ,f,m⟩ := words_exist e i c
  let b := Module.finBasis ℝ f.ker
  let w := exteriorPower.ιMulti ℝ _ (f.ker.subtype ∘ b)
  have hl : LineGroup (fullGroup H.horizontal) (σ.exterior _) w := fun a =>
    (m.stabilises H a).trans (plucker b (σ.injective a))
  intro a ha
  obtain ⟨X,hx,p⟩ := polar_log (det_op a)
  refine ⟨_,hx,p,fun t => ?_⟩
  have y : flow X 1 ∈ operators (fullGroup H.horizontal) := by
    rw [p]
    exact operators_mul (h a ha) (mem_operators.mpr ha)
  obtain ⟨d,r,u⟩ := y
  have l := (hl d).mp r
  rw [u] at l
  obtain ⟨a',v⟩ := flow_equiv X t
  exact ⟨a',(hl a').mpr (v.symm ▸ line_powers _ hx l t),v⟩

end SymbolComplex

end QINilpotent.PaperII
