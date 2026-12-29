module

public import QINilpotent.PaperII.SymbolLossLie.Extend

/-! Descent for arbitrary finite-dimensional Lie targets. Equivariance is required only for the derived algebra. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolLoss
open SymbolTest
open Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped RealInnerProductSpace InnerProduct ContDiff

universe uv
variable {G L : Type*} {V : Type uv} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β δ κ : T →ₗ[ℝ] ℝ}
    {n j k r q : ℕ} {u v : V} {x y : L} {C : Chain L n} {B : Chain L (n+1)}
    {b₁ : V ≃ₗ[ℝ] V} {A₁ : L →L[ℝ] L}
variable {M : Type uv} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {r s : M} {w : M →ₗ[ℝ] ℂ} {S : Submodule ℂ (M →ₗ[ℝ] ℂ)}
    {R : Cohomology H 1 q M} {d : Line Y μ}
    {X U : V →L[ℝ] V} {B₂ : Chain L 2}
    {C₁ : Chain L 1} {C₃ : Chain L 3}
    {ξ : L →L[ℝ] ℝ}
variable {W : Type*} [LieRing W] [LieAlgebra ℝ W] [FiniteDimensional ℝ W]
    {f : V →ₗ[ℝ] W} {F : L →ₗ[ℝ] W} {A : End ℝ W}
variable (g : Generated (fullGroup H.horizontal) Y μ)

omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ V] [FiniteDimensional ℝ L] in
theorem Approx.finish (p : Approx H f (2*c+2) F) : Extends H f := by
  refine ⟨F,LinearMap.ext p.first,?_⟩
  intro u v
  induction u using H.layer_induction with
  | zero => simp
  | add x y a b => rw [map_add,add_apply,map_add,map_add,add_lie,a,b]
  | mem j u h =>
    induction v using H.layer_induction with
    | zero => simp
    | add x y a b => rw [map_add,map_add,map_add,lie_add,a,b]
    | mem k v w =>
      by_cases a : c ≤ j
      · rw [H.higher_zero a,Submodule.mem_bot] at h
        simp [h]
      by_cases b : c ≤ k
      · rw [H.higher_zero b,Submodule.mem_bot] at w
        simp [w]
      exact p.bracket h w (by omega)

variable [IsIsometricSMul G G] (bad : ¬ globalAffinity D)
include g bad

theorem Model.descend {m : ℕ} (u : Model H d m f) : Extends H f := by
  have t : ∀ j, ∃ F, Approx H f (j+2) F := by
    intro j
    induction j with
    | zero =>
      refine ⟨f.comp H.first,fun v => congrArg f (H.first_incl v),?_⟩
      intros
      omega
    | succ j ih =>
      obtain ⟨F,p⟩ := ih
      exact u.next g bad p (by omega)
  obtain ⟨F,p⟩ := t (2*c)
  exact p.finish

universe w

omit bad in
theorem descent (r : finrank ℝ (hSpace T μ) = 1) (failure : ¬ globalAffinity D) :
    Descent.{w} H Y μ := by
  obtain ⟨d⟩ := line g.highest.occurs r
  constructor
  · intro h W _ _ _ f t p
    exact (Model.quadratic g d h t p).descend g failure
  · intro full h W _ _ _ f t p
    exact (Model.cubic g d full h t p).descend g failure
  · exact fun h => highest g d failure h

end SymbolLoss

end QINilpotent.PaperII
