module

public import QINilpotent.PaperII.SevenTarget.NoLift

/-! The four block diagonal actions check both conditions on the target. -/
@[expose] public section
namespace QINilpotent.PaperII.Seven
open Module Set
open Images
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne
open scoped Submodule
open SymbolLoss

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {S₀ : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : S₀} {μ ν α β δ κ : S₀ →ₗ[ℝ] ℝ}
    {x y z : V} {A X : V →L[ℝ] V}
variable {f : V →ₗ[ℝ] U} {s : Source (fullGroup H.horizontal) Y μ x rules}
    (h : Intertwines s.peak peak f)

omit [FiniteDimensional ℝ V] in
theorem act {D : End ℝ U} (a : Preserves D) (u : ∀ v, f (A v) = D (f v)) :
    Acts (T.comp f) A (LieAlgebra.ad ℝ W (diag a)) := by
  refine ⟨fun x y => leibniz_lie (diag a) x y,fun v => ?_⟩
  change ⁅diag a,T (f v)⁆ = T (f (A v))
  rw [natural,u]

include h

theorem down (j : Bool) :
    Acts (T.comp f) (s.F j) (LieAlgebra.ad ℝ W (diag (lower j))) :=
  act (lower j) (h.lower j)

theorem up (j : Bool) :
    Acts (T.comp f) ((s.F j)†) (LieAlgebra.ad ℝ W (diag (upper j))) :=
  act (upper j) (h.raise j)

theorem target : Target H (T.comp f) := by
  refine ⟨s.action (fun j => ⟨⟨_,down h j⟩,⟨_,up h j⟩⟩),fun K e => ?_⟩
  have m (j) : s.F j ∈ derived (alg (fullGroup H.horizontal)) := by
    obtain ⟨α,a,l⟩ := s.simple j
    exact root_derived s.torus.le l (neg_ne_zero.mpr (ne_of_positive a.1))
  exact separate (fun j => e _ (m j) _ (down h j))
    (fun j => e _ ((stable_alg s.closed s.polar).derived_stable (m j)) _ (up h j))

theorem quadratic (j : Bool) : ⁅(T.comp f) x,(T.comp f) (s.F j x)⁆ = 0 := by
  have a : f x = top := h.top
  have m : f (s.F j x) = F j (f x) := h.lower j x
  rw [LinearMap.comp_apply,LinearMap.comp_apply,m,a,simple]

end QINilpotent.PaperII.Seven
