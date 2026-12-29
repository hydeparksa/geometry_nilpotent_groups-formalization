module

public import QINilpotent.PaperII.SymbolComplexSample.Derivative

/-! Real translates of a nonzero vector span the absolute module. -/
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

theorem operator_span (a : Absolute H) (n : v' ≠ 0) :
    Submodule.span ℂ {z | ∃ X ∈ operators (fullGroup H.horizontal), base (actV X) v' = z} = ⊤ := by
  let S := Submodule.span ℂ {z | ∃ X ∈ operators (fullGroup H.horizontal), base (actV X) v' = z}
  have me (X : V →L[ℝ] V) (m : X ∈ operators (fullGroup H.horizontal)) :
      base (actV X) v' ∈ S := Submodule.subset_span ⟨_,m,rfl⟩
  have act (X : V →L[ℝ] V) (m : X ∈ alg (fullGroup H.horizontal)) (Y : V →L[ℝ] V)
      (t : Y ∈ operators (fullGroup H.horizontal)) : dv H (inc X) (base (actV Y) v') ∈ S := by
    refine ((diffV _).atZeroC m _).stationary _ fun s => ?_
    have e : base (actV (flow X s * Y)) =
        (base (actV (flow X s))).comp (base (actV Y)) := base_ext fun _ => rfl
    exact (LinearMap.congr_fun e v') ▸ me _ (operators_mul ((closed_full H).line m s) t)
  have st (X : Vec (V →L[ℝ] V)) (m : X ∈ semisimpleC (fullGroup H.horizontal)) :
      ∀ z ∈ S, dv H X z ∈ S := by
    suffices S ≤ S.comap (dv H X) from fun _ v => this v
    apply Submodule.span_le.mpr
    rintro _ ⟨Y,t,rfl⟩
    refine sub_induction (motive := fun Z => dv H Z (base (actV Y) v') ∈ S)
      (mem_algebra (closed_full H) m) (fun Z p => act Z p Y t) ?_ ?_
    · intro Z W b d
      rw [map_add,LinearMap.add_apply]
      exact S.add_mem b d
    intro r Z b
    rw [map_smul,LinearMap.smul_apply]
    exact S.smul_mem r b
  refine (a S st).resolve_left fun b => n ?_
  have e : base (actV (1 : V →L[ℝ] V)) = LinearMap.id := base_ext fun _ => rfl
  have z := me 1 ⟨1,(fullGroup H.horizontal).one_mem,op_one⟩
  rw [b,e] at z
  exact z

theorem translate_nonzero (a : Absolute H) (n : v' ≠ 0) (t : ξ ≠ 0) :
    ∃ X ∈ operators (fullGroup H.horizontal), hrow ξ X v' ≠ 0 := by
  by_contra! p
  apply t
  apply LinearMap.ker_eq_top.mp
  apply top_unique
  rw [← operator_span a n]
  apply Submodule.span_le.mpr
  rintro _ ⟨X,m,rfl⟩
  exact p X m

theorem crow_nonzero (H : Stratified e D i c) {w : Dual ℂ (Vec (Chain L n))}
    (t : w ≠ 0) (m : X ∈ operators (fullGroup H.horizontal)) : crow H w X ≠ 0 := by
  intro z
  obtain ⟨a,u,rfl⟩ := m
  have l : operator a ∈ operators (fullGroup H.horizontal) := ⟨_,u,rfl⟩
  have p : operator a⁻¹ ∈ operators (fullGroup H.horizontal) :=
    ⟨_,(fullGroup H.horizontal).inv_mem u,rfl⟩
  apply t
  apply base_ext
  intro C
  have e := LinearMap.congr_fun z (inc (actC H n (operator a⁻¹) C))
  rw [crow,LinearMap.comp_apply,base_inc,LinearMap.zero_apply] at e
  have r : actC H n (operator a) (actC H n (operator a⁻¹) C) = C := by
    change pushChain (extend H (operator a) * extend H (operator a⁻¹)) n C = C
    rw [← extend_mul H l p,op_inv,extend_one]
    rfl
  rwa [r] at e

end SymbolComplex

end QINilpotent.PaperII
