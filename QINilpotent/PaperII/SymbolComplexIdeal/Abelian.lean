module

public import QINilpotent.PaperII.SymbolComplexIdeal.Lie

/-! On the abelianisation of the ideal, a lowering commutes with the adjoint of the top generator. -/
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
variable {φ : Dual ℂ (Vec L)}

def Abelian (H : Stratified e D i c) (ρ : Dual ℂ (Vec V)) (φ : Dual ℂ (Vec L)) :=
  ∀ x y, cov H ρ x = 0 → cov H ρ y = 0 → φ (bracketC e x y) = 0

theorem Divides.abelian (f : Divides R P K μ ρ θ l ℓ) (h : K.Highest μ ρ) :
    Abelian H ρ (ℓ.comp point) := by
  intro x y b c
  have t := f.closed h (B₂ := pair x y) (by rw [pair_con,b,c,zero_smul,zero_smul,sub_zero])
  rw [pair_bd,map_neg,neg_eq_zero] at t
  exact t

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] in
theorem Abelian.ad (b : Abelian H ρ φ) (x : Vec L) : Abelian H ρ (φ.comp (bracketC e x)) := by
  intro y z t u
  rw [LinearMap.comp_apply,bracket_jacobi H,map_add,b _ _ (cov_bracket H ρ _ _) u,
    b _ _ t (cov_bracket H ρ _ _),zero_add]

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] in
theorem Abelian.shifted (b : Abelian H ρ φ) (x : Vec L) (j : ℕ) :
    Abelian H ρ (φ.comp (shift e x j)) := by
  induction j with
  | zero => rw [shift,pow_zero]; exact b
  | succ j ih =>
    rw [shift,pow_succ]
    exact ih.ad x

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] in
theorem shift_cov (a : cov H ρ y' = 0) (x : Vec L) (j : ℕ) : cov H ρ (shift e x j y') = 0 := by
  cases j with
  | zero => rwa [shift_zero]
  | succ j => rw [shift_succ,cov_bracket]

theorem Abelian.transport (b : Abelian H ρ φ) (h : K.Highest μ ρ)
    (u : K.Negative X') (v : cov H ρ y' = 0) (x : Vec L) (j : ℕ) :
    φ (dl H X' (shift e x j y')) = φ (shift e x j (dl H X' y')) := by
  have m := mem_algebra (closed_full H) u.1
  induction j generalizing φ with
  | zero => rw [shift_zero,shift_zero]
  | succ j ih =>
    have t : cov H ρ (dl H X' x) = 0 := by
      change ρ (base H.first (dl H X' x)) = 0
      rw [action_first H m,h.top _ u]
    rw [shift_succ,shift_succ,action_bracket H m,map_add,b _ _ t (shift_cov v x j),zero_add]
    exact ih (b.ad _)

theorem shift_letter (r : Eig K.hor μ u') (t : ρ u' = 1) (b : LetterC K μ 0 δ x') (j : ℕ) :
    LetterC K μ j δ (shift e (base i u') j x') := by
  have a := letter_first K μ r (fun z => by rw [z,map_zero] at t; exact zero_ne_one t)
  rw [sub_self] at a
  induction j with
  | zero => rwa [shift_zero]
  | succ j ih =>
    rw [shift_succ]
    simpa only [zero_add] using a.ad ih

end SymbolComplex

end QINilpotent.PaperII
