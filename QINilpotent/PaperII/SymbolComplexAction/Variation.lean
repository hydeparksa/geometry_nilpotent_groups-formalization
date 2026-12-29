module

public import QINilpotent.PaperII.SymbolComplexAction.Natural

/-! Differentiating a vector and a linear map varying together, and differentiating the dual action. -/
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
theorem vary {p : ℝ → E} {r : E} (v : Tangent p r) {F : ℝ → E →ₗ[ℝ] J} {A : E →ₗ[ℝ] J}
    (h : ∀ x, Tangent (fun t => F t x) (A x)) :
    Tangent (fun t => F t (p t)) (F 0 r + A (p 0)) := by
  let _ : AddCommGroup E := Module.addCommMonoidToAddCommGroup ℝ
  intro l
  let b := Module.finBasis ℝ E
  have w (x : E) (B : E →ₗ[ℝ] J) :
      l (B x) = ∑ j, (b.coord j x : ℂ) * l (B (b j)) := by
    conv_lhs => rw [← b.sum_repr x,map_sum,map_sum]
    simp only [map_smul,Complex.real_smul,Basis.coord_apply]
  rw [map_add,w,w,← Finset.sum_add_distrib]
  conv => arg 1; intro t; rw [w]
  exact HasDerivAt.fun_sum fun j _ =>
    (v (Complex.ofRealCLM.toLinearMap.comp (b.coord j))).fun_mul (h (b j) l)

omit [Module.Finite ℝ E] in
theorem Tangent.real {p : ℝ → E} {x : E} (h : Tangent p x) (f : Dual ℝ E) :
    HasDerivAt (fun t => f (p t)) (f x) 0 :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ (h (Complex.ofRealCLM.toLinearMap.comp f))

theorem dual_tangent {F : ℝ → End ℝ E} {A : End ℝ E} (h : ∀ x, Tangent (fun t => F t x) (A x))
    (l : Dual ℝ E) : Tangent (fun t => l.comp (F t)) (l.comp A) := by
  let _ : AddCommGroup E := Module.addCommMonoidToAddCommGroup ℝ
  intro k
  obtain ⟨x,hx⟩ := (Module.evalEquiv ℝ E).surjective (Complex.reLm.comp k)
  obtain ⟨y,hy⟩ := (Module.evalEquiv ℝ E).surjective (Complex.imLm.comp k)
  have f (m : Dual ℝ E) : k m = (m x : ℂ) + (m y : ℂ) * Complex.I := by
    have r : m x = (k m).re := LinearMap.congr_fun hx m
    have s : m y = (k m).im := LinearMap.congr_fun hy m
    rw [r,s,Complex.re_add_im]
  simp_rw [f]
  exact (h x (Complex.ofRealCLM.toLinearMap.comp l)).add
    ((h y (Complex.ofRealCLM.toLinearMap.comp l)).mul_const Complex.I)

end SymbolComplex

end QINilpotent.PaperII
