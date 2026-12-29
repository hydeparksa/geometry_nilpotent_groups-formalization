module

public import QINilpotent.PaperII.SymbolComplexIdeal.Point

/-! Brackets and homogeneous words in the complexified Carnot algebra. -/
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
    {A : L →L[ℝ] L} {X Y : V →L[ℝ] V}
variable {x' y' : Vec L} {u' v' : Vec V} {C' : Vec (Chain L n)} {B' : Vec (Chain L (n+1))}
    {α : Dual ℂ (Vec L)} {ξ : Dual ℂ (Vec V)}
variable {E J : Type*} [AddCommMonoid E] [Module ℝ E] [Module.Finite ℝ E]
    [AddCommMonoid J] [Module ℝ J] [Module.Finite ℝ J]
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {G₀ : Subgroup (V ≃ₗ[ℝ] V)} {u₀ : (V →L[ℝ] V) → End ℝ E}
    {X' Y' : Vec (V →L[ℝ] V)}
variable {ι : Type*} {σ θ κ δ ν μ : ι → ℝ}
variable {K : ChamberC H ι} {ρ : Dual ℂ (Vec V)} {R : Cohomology H 1 q M}
variable {S : Submodule ℂ (M →ₗ[ℝ] ℂ)} {P : Gauge H 1} {l : Dual ℂ (Vec M)}
variable {C₀ : Vec (Chain L 0)} {C₁ : Vec (Chain L 1)} {B₂ : Vec (Chain L 2)}
    {C₃ : Vec (Chain L 3)}
variable {ℓ : Dual ℂ (Vec (Chain L 1))}

omit [FiniteDimensional ℝ L] in
theorem bracket_inc (e : ExpChart G L) (X Y : L) : bracketC e (inc X) (inc Y) = inc (e.ad X Y) :=
  by rw [bracketC,base₂_inc,base_inc]; rfl

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] in
theorem bracket_skew (H : Stratified e D i c) (X Y : Vec L) : bracketC e X Y = -bracketC e Y X := by
  induction X using vec_induction with
  | add v w p q => rw [map_add,LinearMap.add_apply,p,q,map_add,neg_add]
  | mul t v p => rw [map_smul,LinearMap.smul_apply,p,map_smul,smul_neg]
  | real v =>
    induction Y using vec_induction with
    | real w =>
      rw [bracket_inc,bracket_inc,ExpChart.ad_skew H.smooth,map_neg]
    | add z w p q => rw [map_add,p,q,map_add,LinearMap.add_apply,neg_add]
    | mul t w p => rw [map_smul,p,map_smul,LinearMap.smul_apply,smul_neg]

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] in
theorem bracket_jacobi (H : Stratified e D i c) (X Y Z : Vec L) :
    bracketC e X (bracketC e Y Z) =
      bracketC e (bracketC e X Y) Z + bracketC e Y (bracketC e X Z) := by
  induction X using vec_induction with
  | add v w p q =>
    simp only [map_add,LinearMap.add_apply,p,q]
    abel
  | mul t v p => simp only [map_smul,LinearMap.smul_apply,p,smul_add]
  | real v =>
    induction Y using vec_induction with
    | add y w p q =>
      simp only [map_add,LinearMap.add_apply,p,q]
      abel
    | mul t w p => simp only [map_smul,LinearMap.smul_apply,p,smul_add]
    | real w =>
      induction Z using vec_induction with
      | add z a p q =>
        simp only [map_add,p,q]
        abel
      | mul t z p => simp only [map_smul,p,smul_add]
      | real z => simp only [bracket_inc]; rw [ExpChart.ad_leibniz H.smooth,map_add]

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] in
theorem cov_bracket (H : Stratified e D i c) (ρ : Dual ℂ (Vec V)) (x y : Vec L) :
    cov H ρ (bracketC e x y) = 0 := by
  induction x using vec_induction with
  | add v w p q => rw [map_add,LinearMap.add_apply,map_add,p,q,zero_add]
  | mul t v p => rw [map_smul,LinearMap.smul_apply,map_smul,p,smul_zero]
  | real v =>
    induction y using vec_induction with
    | real w =>
      change ρ (base H.first (bracketC e (inc v) (inc w))) = 0
      rw [bracket_inc,base_inc,H.first_ad,map_zero,map_zero]
    | add z w p q => rw [map_add,map_add,p,q,zero_add]
    | mul t w p => rw [map_smul,map_smul,p,smul_zero]

noncomputable def shift (e : ExpChart G L) (x : Vec L) (j : ℕ) := (bracketC e x)^j

omit [FiniteDimensional ℝ L] in
theorem shift_zero (e : ExpChart G L) (x y : Vec L) : shift e x 0 y = y := by
  rw [shift,pow_zero]; rfl

omit [FiniteDimensional ℝ L] in
theorem shift_succ (e : ExpChart G L) (x y : Vec L) (j : ℕ) :
    shift e x (j+1) y = bracketC e x (shift e x j y) := by
  rw [shift,pow_succ']; rfl

omit [FiniteDimensional ℝ L] in
theorem shift_right (e : ExpChart G L) (x y : Vec L) (j : ℕ) :
    shift e x (j+1) y = shift e x j (bracketC e x y) := by
  rw [shift,pow_succ]; rfl

end SymbolComplex

end QINilpotent.PaperII
