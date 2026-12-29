module

public import QINilpotent.PaperII.SymbolComplexRoots.Data
public import QINilpotent.PaperII.SymbolComplexSample.Table

/-! Tangent vectors to subspaces and to real orbits in complexifications. -/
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

def CTangent {E : Type*} [AddCommGroup E] [Module ℂ E] (p : ℝ → E) (x : E) :=
  ∀ l : Dual ℂ E, HasDerivAt (fun t => l (p t)) (l x) 0

theorem CTangent.stationary {E : Type*} [AddCommGroup E] [Module ℂ E] {p : ℝ → E}
    {x : E} (a : CTangent p x) (J : Submodule ℂ E) (h : ∀ t, p t ∈ J) : x ∈ J := by
  by_contra v
  obtain ⟨l,u⟩ := Module.Projective.exists_dual_ne_zero ℂ
    (mt (Submodule.Quotient.mk_eq_zero J).mp v)
  have f := a (l.comp J.mkQ)
  have z (t : ℝ) : J.mkQ (p t) = 0 := (Submodule.Quotient.mk_eq_zero J).mpr (h t)
  simp only [LinearMap.comp_apply,z,map_zero] at f
  exact u (f.unique (hasDerivAt_const _ _))

theorem CTangent.pi {I : Type*} [Finite I] {p : ℝ → I → ℂ} {x : I → ℂ}
    (a : ∀ j, HasDerivAt (fun t => p t j) (x j) 0) : CTangent p x := by
  let _ := Fintype.ofFinite I
  intro l
  have t : HasDerivAt p x 0 := hasDerivAt_pi.mpr a
  exact (l.restrictScalars ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ t

omit [Module.Finite ℝ E] in
theorem Diff.atZeroC (B : Diff G₀ u₀) (h : X ∈ alg G₀) (x : Vec E) :
    CTangent (fun t => base (u₀ (flow X t)) x) (B.dc (inc X) x) := by
  rw [B.dc_inc]
  induction x using vec_induction with
  | real v =>
    intro l
    simp only [base_inc]
    exact B.atZero h v (row l)
  | add v w p q =>
    intro l
    simp only [map_add]
    exact (p l).fun_add (q l)
  | mul t v p =>
    intro l
    simp only [map_smul,smul_eq_mul]
    exact (p l).const_mul t

end SymbolComplex

end QINilpotent.PaperII
