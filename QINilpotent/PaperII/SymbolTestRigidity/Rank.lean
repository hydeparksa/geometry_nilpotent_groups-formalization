module

public import QINilpotent.PaperII.SymbolTestRigidity.Centre

/-! The real and imaginary parts of the rank condition for the centraliser. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolTest
open Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open Detection
open scoped RealInnerProductSpace InnerProduct ContDiff
variable {V M : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a : V ≃ₗ[ℝ] V} {A X : V →L[ℝ] V}
    {ρ : Rep G M} {E : Submodule ℝ M} {S : Submodule ℂ (M →ₗ[ℝ] ℂ)}
    {T : Submodule ℝ (V →L[ℝ] V)}

noncomputable def centreMaps (T : Submodule ℝ (V →L[ℝ] V)) : Submodule ℝ (V →ₗ[ℝ] V) :=
  (centraliser T).map (LinearMap.toContinuousLinearMap.symm.toLinearMap)

theorem no_rank (h : derived T = T) (z : ∀ x : V, (∀ X ∈ T, X x = 0) → x = 0) :
    Moments.NoRankOne (centreMaps T).subtype := by
  intro l r u v A B a b
  let e := Module.finBasis ℝ V
  let w (i) := (e.coord i u:ℂ) + Complex.I * e.coord i v
  let ξ (j) := (l (e j):ℂ) + Complex.I * r (e j)
  by_cases f : ξ = 0
  · have g (j) : l (e j) = 0 ∧ r (e j) = 0 := by
      have t : ξ j = 0 := congrFun f j
      have s := congrArg Complex.re t
      have k := congrArg Complex.im t
      simp [ξ] at s k
      exact ⟨s,k⟩
    exact Or.inl ⟨e.ext fun j => (g j).1,e.ext fun j => (g j).2⟩
  have p : w = 0 := by
    by_contra x
    apply rank_free e h z w ξ x f
    obtain ⟨X,t,d⟩ := A.property
    obtain ⟨Y,s,g⟩ := B.property
    have qa (j) : X (e j) = l (e j) • u - r (e j) • v :=
      (DFunLike.congr_fun d (e j)).trans (a (e j))
    have qb (j) : Y (e j) = r (e j) • u + l (e j) • v :=
      (DFunLike.congr_fun g (e j)).trans (b (e j))
    refine ⟨⟨X,t,?_⟩,⟨Y,s,?_⟩⟩
    · ext ⟨i,j⟩
      change e.coord i (X (e j)) = (w i * ξ j).re
      simp [qa,w,ξ]
      ring
    · ext ⟨i,j⟩
      change e.coord i (Y (e j)) = (w i * ξ j).im
      simp [qb,w,ξ]
      ring
  have d (i) : e.coord i u = 0 ∧ e.coord i v = 0 := by
    have t : w i = 0 := congrFun p i
    have s := congrArg Complex.re t
    have k := congrArg Complex.im t
    simp [w] at s k
    exact ⟨s,k⟩
  right
  constructor
  · apply e.ext_elem
    intro i
    rw [← Basis.coord_apply,← Basis.coord_apply,map_zero]
    exact (d i).1
  · apply e.ext_elem
    intro i
    rw [← Basis.coord_apply,← Basis.coord_apply,map_zero]
    exact (d i).2

end SymbolTest

end QINilpotent.PaperII
