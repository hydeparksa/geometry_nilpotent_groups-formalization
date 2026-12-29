module

public import QINilpotent.PaperII.SymbolComplexAction.Complex

/-! Leibniz rules for equivariant bilinear maps, applied to the bracket and insertion. -/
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

omit [Module.Finite ℝ J] in
theorem Diff.bilinear {K : Type*} [AddCommMonoid K] [Module ℝ K] [Module.Finite ℝ K]
    {u₁ : (V →L[ℝ] V) → End ℝ J} {u₂ : (V →L[ℝ] V) → End ℝ K}
    (A : Diff G₀ u₀) (B : Diff G₀ u₁) (C : Diff G₀ u₂)
    (h : ClosedGroup G₀) (b : E →ₗ[ℝ] J →ₗ[ℝ] K)
    (i : ∀ x, u₀ 1 x = x) (j : ∀ y, u₁ 1 y = y)
    (m : ∀ ⦃U⦄, U ∈ operators G₀ → ∀ x y, u₂ U (b x y) = b (u₀ U x) (u₁ U y))
    (p : X' ∈ (alg G₀).baseChange ℂ) (x : Vec E) (y : Vec J) :
    C.dc X' (base₂ b x y) = base₂ b (A.dc X' x) y + base₂ b x (B.dc X' y) := by
  have t {X} (r : X ∈ alg G₀) (a : E) (z : J) :
      C.d X (b a z) = b (A.d X a) z + b a (B.d X z) := by
    have d := (A.atZero r a).bilin (B.atZero r z) b
    rw [flow_unit,i,j] at d
    exact (C.atZero r _).same d fun t => m (h.line r _) _ _
  refine sub_induction (motive := fun X => C.dc X (base₂ b x y) =
    base₂ b (A.dc X x) y + base₂ b x (B.dc X y)) p ?_ ?_ ?_
  · intro X r
    rw [dc_inc,dc_inc,dc_inc]
    induction x using vec_induction with
    | real u =>
      induction y using vec_induction with
      | real v => simp only [base_inc,base₂_inc,t r,map_add]
      | add a z d s => simp only [map_add,d,s]; rw [add_add_add_comm]
      | mul r x v => simp only [map_smul,v,smul_add]
    | add a z d s => simp only [map_add,LinearMap.add_apply,d,s]; rw [add_add_add_comm]
    | mul r x v => simp only [map_smul,LinearMap.smul_apply,v,smul_add]
  · intro X Y a b
    simp only [map_add,LinearMap.add_apply,a,b]
    rw [add_add_add_comm]
  · intro t X a
    simp only [map_smul,LinearMap.smul_apply,a,smul_add]

noncomputable def bracketR (e : ExpChart G L) : L →ₗ[ℝ] L →ₗ[ℝ] L where
  toFun x := (e.ad x).toLinearMap
  map_add' x y := by rw [map_add]; rfl
  map_smul' t x := by rw [map_smul]; rfl

noncomputable abbrev bracketC (e : ExpChart G L) := base₂ (bracketR e)

theorem oneL (H : Stratified e D i c) (x : L) : actL H 1 x = x := by rw [actL,extend_one]; rfl

theorem oneC (H : Stratified e D i c) (C : Chain L n) : actC H n 1 C = C := by
  rw [actC,extend_one]
  exact ContinuousLinearMap.ext fun a => congrArg C (ContinuousAlternatingMap.ext fun _ => rfl)

theorem action_bracket (H : Stratified e D i c) (p : X' ∈ (alg (fullGroup H.horizontal)).baseChange ℂ)
    (x y : Vec L) : (diffL H).dc X' (bracketC e x y) =
      bracketC e ((diffL H).dc X' x) y + bracketC e x ((diffL H).dc X' y) := by
  refine (diffL H).bilinear (diffL H) (diffL H) (closed_full H) (bracketR e)
    (oneL H) (oneL H) ?_ p x y
  rintro _ ⟨a,m,rfl⟩ u v
  exact Homology.bracket (extend_realises H m) u v

theorem action_ins (H : Stratified e D i c) (p : X' ∈ (alg (fullGroup H.horizontal)).baseChange ℂ)
    (x : Vec L) (C : Vec (Chain L n)) : (diffC H _).dc X' (ins n x C) =
      ins n ((diffL H).dc X' x) C + ins n x ((diffC H _).dc X' C) := by
  refine (diffL H).bilinear (diffC H n) (diffC H (n+1)) (closed_full H) (insR n)
    (oneL H) (oneC H) ?_ p x C
  intro U _ u v
  exact push_insert _ u v

end SymbolComplex

end QINilpotent.PaperII
