module

public import QINilpotent.PaperII.SymbolComplexCartan.Axes

/-! The chosen Cartan is its own centraliser in the complex derived algebra. -/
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

theorem br_star_sym (h : X† = X) (z : br X B = 0) : br X (B†) = 0 := by
  rw [br_skew,← h,← br_adj,z,map_zero,neg_zero]

theorem br_star_skew (h : X† = -X) (z : br X B = 0) : br X (B†) = 0 := by
  have t := congrArg (adjR V) z
  change (br X B)† = (0 : V →L[ℝ] V)† at t
  rwa [br_adj,h,map_neg,br_skew,neg_neg,map_zero] at t

include t cl pol in
theorem commute_slice (v : X ∈ alg G₀) (m : ∀ Z ∈ slice G₀ T, br Z X = 0)
    (Z) (h : Z ∈ T) : br Z X = 0 := by
  rw [← t.split cl pol] at h
  obtain ⟨A,a,B,b,rfl⟩ := Submodule.mem_sup.mp h
  rw [map_add,LinearMap.add_apply,m B b,
    ((mem_centre (closed_alg cl) (stable_alg cl pol)).mp a.1).2 _ v,add_zero]

include t s cl pol in
theorem central_real (v : X ∈ derived (alg G₀))
    (m : ∀ Z ∈ slice G₀ T, br Z X = 0) (n : ∀ Z ∈ U, br Z X = 0) :
    X ∈ slice G₀ T ⊔ U := by
  have z := (stable_alg cl pol).derived_stable v
  have d := commute_slice t cl pol ((closed_alg cl).ideal.le v) m
  have u : X + X† ∈ slice G₀ T := by
    have r := Submodule.add_mem _ v z
    refine ⟨t.maximal ((closed_alg cl).ideal.le r) ?_ ?_,r⟩
    · rw [map_add,ContinuousLinearMap.adjoint_adjoint,add_comm]
    intro Z h
    rw [br_skew,map_add,d _ h,br_star_sym (t.sym h) (d _ h),add_zero,neg_zero]
  have w : X - X† ∈ U := by
    apply s.maximal (Submodule.sub_mem _ v z)
    · rw [map_sub,ContinuousLinearMap.adjoint_adjoint,neg_sub]
    · intro Z h
      rw [br_skew,map_sub,d _ h,br_star_sym (t.sym h) (d _ h),sub_zero,neg_zero]
    intro Z h
    rw [br_skew,map_sub,n _ h,br_star_skew (s.skew h) (n _ h),sub_zero,neg_zero]
  have e := Submodule.mem_sup.mpr ⟨_,u,_,w,rfl⟩
  rw [show X + X† + (X - X†) = (2:ℝ) • X by rw [two_smul]; abel] at e
  exact (Submodule.smul_mem_iff _ (by norm_num : (2:ℝ) ≠ 0)).mp e

theorem inc_central {X : V →L[ℝ] V} (m : X ∈ slice G₀ T ⊔ U) :
    inc X ∈ Submodule.span ℂ (range (axisMap G₀ T U)) := by
  obtain ⟨A,a,B,b,rfl⟩ := Submodule.mem_sup.mp m
  rw [map_add]
  refine Submodule.add_mem _ (Submodule.subset_span ⟨(⟨A,a⟩,0),axis_split _⟩) ?_
  apply (Submodule.smul_mem_iff _ Complex.I_ne_zero).mp
  exact Submodule.subset_span ⟨(0,⟨B,b⟩),axis_compact _⟩

omit [FiniteDimensional ℝ V] in
theorem comm_re_im (X : V →L[ℝ] V) (b : comm V (inc X) X' = 0) :
    br X (re X') = 0 ∧ br X (im X') = 0 := by
  rw [comm,base₂_inc,base_ker] at b
  exact b

include t s cl pol in
theorem central_complex (u : X' ∈ semisimpleC G₀)
    (m : ∀ Z, comm V (axisMap G₀ T U Z) X' = 0) :
    X' ∈ Submodule.span ℂ (range (axisMap G₀ T U)) := by
  have i (Z) (h : Z ∈ slice G₀ T) := comm_re_im Z
    (show comm V (inc Z) X' = 0 by simpa only [axis_split] using m (⟨Z,h⟩,0))
  have j (Z) (h : Z ∈ U) : br Z (re X') = 0 ∧ br Z (im X') = 0 := by
    have e := m (0,⟨Z,h⟩)
    rw [axis_compact,map_smul,LinearMap.smul_apply] at e
    exact comm_re_im Z ((smul_eq_zero.mp e).resolve_left Complex.I_ne_zero)
  obtain ⟨a,b⟩ := mem_base.mp u
  rw [← expansion X']
  exact Submodule.add_mem _
    (inc_central (central_real t s cl pol a (fun Z h => (i Z h).1) (fun Z h => (j Z h).1)))
    (Submodule.smul_mem _ _
      (inc_central (central_real t s cl pol b (fun Z h => (i Z h).2) (fun Z h => (j Z h).2))))

end SymbolComplex

end QINilpotent.PaperII
