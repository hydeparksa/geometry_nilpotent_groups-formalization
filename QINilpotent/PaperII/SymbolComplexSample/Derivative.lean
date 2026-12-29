module

public import QINilpotent.PaperII.SymbolComplexSample.Tangent
public import QINilpotent.PaperII.SymbolTestField.Covariance

/-! Differentiating a product of complex symbol coordinates along a real orbit. -/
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
variable {I I' : Type*} {w : Dual ℂ (Vec (Chain L n))}
    {U : Chain L n →ₗ[ℝ] Bundle H} {r' : ℕ}
    (f : Basis I ℂ (Vec V)) (g : Basis I' ℂ (Vec (Chain L n)))

noncomputable abbrev CharH (H : Stratified e D i c) (U : Chain L n →ₗ[ℝ] Bundle H) :=
  CharC ((act H).comp i) U

noncomputable def hrow (ξ : Dual ℂ (Vec V)) (A : V →L[ℝ] V) :=
  ξ.comp (base A.toLinearMap)

noncomputable def crow (H : Stratified e D i c) (w : Dual ℂ (Vec (Chain L n))) (A : V →L[ℝ] V) :=
  w.comp (base (actC H n A))

omit [FiniteDimensional ℝ V] in
theorem hrow_zero (ξ : Dual ℂ (Vec V)) (X : V →L[ℝ] V) : hrow ξ (flow X 0) = ξ := by
  apply base_ext
  intro v
  rw [hrow,LinearMap.comp_apply,base_inc,flow_unit]
  rfl

theorem crow_zero (H : Stratified e D i c) (w : Dual ℂ (Vec (Chain L n))) (X : V →L[ℝ] V) :
    crow H w (flow X 0) = w := by
  apply base_ext
  intro v
  rw [crow,LinearMap.comp_apply,base_inc,actC,flow_unit,extend_one]
  rfl

theorem translate_char (c : Covariant H U) (t : CharH H U ξ w)
    (m : X ∈ operators (fullGroup H.horizontal)) : CharH H U (hrow ξ X) (crow H w X) := by
  have r : row (hrow ξ X) = (row ξ).comp X.toLinearMap := by
    ext x
    rw [row_apply,hrow,LinearMap.comp_apply,base_inc]
    rfl
  have s : row (crow H w X) = (row w).comp (actC H n X) := by
    apply LinearMap.ext
    intro x
    rw [row_apply,crow,LinearMap.comp_apply,base_inc]
    rfl
  unfold CharH CharC
  rw [r,s]
  exact c.character t m

noncomputable def delta (H : Stratified e D i c)
    (ξ : Dual ℂ (Vec V)) (w : Dual ℂ (Vec (Chain L n))) (j : I') :
    List I → Dual ℂ (Vec (V →L[ℝ] V))
  | [] => w.comp ((LinearMap.applyₗ (R := ℂ) (g j)).comp (dc H n))
  | a::l => ((l.map (ξ ∘ f)).prod * w (g j)) •
      (ξ.comp ((LinearMap.applyₗ (R := ℂ) (f a)).comp (dv H))) +
      ξ (f a) • delta H ξ w j l

theorem delta_cons (H : Stratified e D i c) (x : Vec (V →L[ℝ] V)) (a : I) (l : List I) (j : I') :
    delta f g H ξ w j (a::l) x = ξ (dv H x (f a)) * ((l.map (ξ ∘ f)).prod * w (g j))
        + ξ (f a) * delta f g H ξ w j l x := by
  rw [delta,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,
    mul_comm]
  rfl

theorem delta_deriv (H : Stratified e D i c) (h : X ∈ alg (fullGroup H.horizontal)) (l : List I)
    (j : I') : HasDerivAt (fun t => (l.map (hrow ξ (flow X t) ∘ f)).prod *
      crow H w (flow X t) (g j)) (delta f g H ξ w j l (inc X)) 0 := by
  induction l with
  | nil =>
    simp only [List.map_nil,List.prod_nil,one_mul]
    exact (diffC H n).atZeroC h (g j) w
  | cons a l ih =>
    have p : HasDerivAt (fun t => hrow ξ (flow X t) (f a)) (ξ (dv H (inc X) (f a))) 0 :=
      (diffV (fullGroup H.horizontal)).atZeroC h _ ξ
    have d := p.fun_mul ih
    rw [hrow_zero,crow_zero] at d
    simp only [List.map_cons,List.prod_cons,Function.comp_apply,mul_assoc,delta_cons]
    exact d

end SymbolComplex

end QINilpotent.PaperII
