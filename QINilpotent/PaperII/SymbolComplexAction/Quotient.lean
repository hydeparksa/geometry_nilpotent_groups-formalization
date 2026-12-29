module

public import QINilpotent.PaperII.SymbolComplexAction.Tangent

/-! Differentiating a real action given as a quotient of a transpose-compatible representation. -/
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

structure Diff (G₀ : Subgroup (V ≃ₗ[ℝ] V)) (u : (V →L[ℝ] V) → End ℝ E) where
  d : (V →L[ℝ] V) →ₗ[ℝ] End ℝ E
  atZero : ∀ ⦃X⦄, X ∈ alg G₀ → ∀ x, Tangent (fun t => u (flow X t) x) (d X x)
  leibniz : ∀ ⦃X Y⦄, X ∈ alg G₀ → Y ∈ alg G₀ →
    ∀ x, d X (d Y x) = d Y (d X x) + d (br X Y) x

theorem diff_source (h : ClosedGroup G₀) (ρ : Rep G₀ M) (f : M →ₗ[ℝ] E)
    (s : Function.Surjective f) (eq : ∀ ⦃A⦄, A ∈ operators G₀ → ∀ x,
      u₀ A (f x) = f (ρ.act A x)) : Nonempty (Diff G₀ u₀) := by
  let _ : AddCommGroup E := Module.addCommMonoidToAddCommGroup ℝ
  obtain ⟨j,l⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr s)
  have w (x) : f (j x) = x := LinearMap.congr_fun l x
  let d : (V →L[ℝ] V) →ₗ[ℝ] End ℝ E :=
    { toFun := fun X => (f.comp (ρ.d X).toLinearMap).comp j
      map_add' X Y := LinearMap.ext fun x => by
        change f (ρ.d (X+Y) (j x)) = f (ρ.d X (j x)) + f (ρ.d Y (j x))
        rw [map_add,add_apply,map_add]
      map_smul' t X := LinearMap.ext fun x => by
        change f (ρ.d (t • X) (j x)) = t • f (ρ.d X (j x))
        rw [map_smul,smul_apply,map_smul] }
  have m (X : V →L[ℝ] V) (a : X ∈ alg G₀) (x : M) :
      Tangent (fun t => u₀ (flow X t) (f x)) (f (ρ.d X x)) := by
    have y (t : ℝ) := eq (h.line a t) x
    simp_rw [y]
    exact (tangent_of_derivative (Detection.vector_deriv ρ X x)).map f
  have v (X : V →L[ℝ] V) (a : X ∈ alg G₀) (x : E) :
      Tangent (fun t => u₀ (flow X t) x) (d X x) := by
    have t := m X a (j x)
    rw [w] at t
    exact t
  have p {X : V →L[ℝ] V} (a : X ∈ alg G₀) (x : M) : d X (f x) = f (ρ.d X x) :=
    (v X a _).unique (m X a x)
  refine ⟨d,v,?_⟩
  intro X Y a b e
  obtain ⟨x,rfl⟩ := s e
  rw [p b,p a,p a,p b,p (closed_alg h a b),ρ.d_br h a b,← map_add]
  exact congrArg f (apply_br rfl x)

noncomputable def actL (H : Stratified e D i c) (A : V →L[ℝ] V) := (extend H A).toLinearMap

noncomputable def actC (H : Stratified e D i c) (n : ℕ) (A : V →L[ℝ] V) :=
  pushChain (extend H A) n

noncomputable def diffL (H : Stratified e D i c) : Diff (fullGroup H.horizontal) (actL H) := by
  apply Classical.choice
  obtain ⟨W,ng,ip,fd,σ,b,d⟩ := words_exist e i c
  apply diff_source (closed_full H) (ofAction _ σ) b (d.surjective H)
  rintro _ ⟨a,m,rfl⟩ x
  exact words_natural d (extend_realises H m) x

noncomputable def diffC (H : Stratified e D i c) (n : ℕ) :
    Diff (fullGroup H.horizontal) (actC H n) := by
  apply Classical.choice
  obtain ⟨W,ng,ip,fd,σ,b,d⟩ := words_exist e i c
  apply diff_source (closed_full H) (ofAction _ (σ.exterior n)) (chain b n)
    (chain_surjective (d.surjective H) n)
  rintro _ ⟨a,m,rfl⟩ x
  exact (equivariant d (extend_realises H m) x).symm

end SymbolComplex

end QINilpotent.PaperII
