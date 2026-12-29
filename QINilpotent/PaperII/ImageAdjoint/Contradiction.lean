module

public import QINilpotent.PaperII.ImageAdjoint.Target

/-! The height bound kills the simple brackets. On the other hand a root and its coroot cannot be images of horizontal vectors in a nilpotent model. -/
@[expose] public section
namespace QINilpotent.PaperII.Images
open Module Set
open Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne
open scoped Submodule
open SymbolLoss
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

universe w
variable {G L : Type*} {V : Type w} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β δ κ : T →ₗ[ℝ] ℝ}
    {x y z : V} {A X : V →L[ℝ] V}
variable {ι : Type*} {R : Rules ι}

namespace Source
variable (s : Source (fullGroup H.horizontal) Y μ x R)
    {B : V →L[ℝ] V} {m : s.Model B} {f : V →ₗ[ℝ] (V →L[ℝ] V)}
    (h : Intertwines s.peak (s.model m) f) (z : B ∈ derived (alg (fullGroup H.horizontal)))

theorem simple_brackets (t : TopWeight Y μ) (k : B ∈ rootSpace (fullGroup H.horizontal) T ν)
    (u : ∀ α ∈ nodes (fullGroup H.horizontal) Y, α Y < ν Y) (j : ι) :
    ⁅s.intoDerived h z x,s.intoDerived h z (s.F j x)⁆ = 0 := by
  obtain ⟨α,a,l⟩ := s.simple j
  have n : B (s.F j x) = 0 := by
    by_contra n
    have d := t.top _ (mem_weights.mpr ⟨_,root_shift k (root_shift l s.top),n⟩)
    simp only [LinearMap.add_apply,LinearMap.neg_apply] at d
    linarith [u _ a]
  apply Subtype.ext
  change br (f x) (f (s.F j x)) = 0
  rw [show f x = B from h.top,← s.equivariant h z,n,map_zero]

theorem impossible (k : B ∈ rootSpace (fullGroup H.horizontal) T ν) (nz : B ≠ 0) (p : ν ≠ 0)
    (e : Extends H (s.intoDerived h z)) : False := by
  have a := s.torus.adj_root s.closed s.polar k
  have u := s.torus.root_commutator s.closed s.polar a
  rw [ContinuousLinearMap.adjoint_adjoint] at u
  have b : f x = B := h.top
  have v : (B†) ≠ 0 := by
    intro eq
    exact nz (by rw [← ContinuousLinearMap.adjoint_adjoint B,eq,map_zero])
  have w := (mul_pos (frob_pos v) (sharp_pos p)).ne'
  apply no_eigen (y := -((B†) x)) e (x := x) (fun d => nz (b.symm.trans (congrArg Subtype.val d))) w
  apply Subtype.ext
  change br (f (-((B†) x))) (f x) = _ • f x
  rw [map_neg,s.equivariant h ((stable_alg s.closed s.polar).derived_stable z),b,
    ← br_skew,u,map_smul br,LinearMap.smul_apply,k.2,smul_smul]

theorem exclude (d : Descent.{w} H Y μ) (q : Quadratic H Y μ) (t : TopWeight Y μ)
    (k : B ∈ rootSpace (fullGroup H.horizontal) T ν) (nz : B ≠ 0) (p : ν ≠ 0)
    (u : ∀ α ∈ nodes (fullGroup H.horizontal) Y, α Y < ν Y) (a : s.Model B) : False := by
  obtain ⟨f,h⟩ := s.find_model a
  have r := root_derived s.torus.le k p
  exact s.impossible h r k nz p (d.quadratic q (s.target h r)
    (s.test (s.simple_brackets h r t k u)))

end Source

end QINilpotent.PaperII.Images
