module

public import QINilpotent.PaperII.LargeCycle.Positive

/-! Iteration in even steps contradicts the vanishing of the high strata of a Carnot algebra. -/
@[expose] public section
namespace QINilpotent.PaperII.LargeMatrix
open Module Set
open Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne
open scoped Submodule
open SymbolLoss
open Images
open Spherical
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

universe w
variable {G L : Type*} {V : Type w} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β δ κ : T →ₗ[ℝ] ℝ}
    {x y z : V} {A X J : V →L[ℝ] V}
variable {t : ℝ} (d : Large (fullGroup H.horizontal) Y μ α x J t)

theorem no_lift (u : Extends H (image d)) : False := by
  obtain ⟨P,t,r⟩ := u
  have v (z) : P (i z) = image d z := LinearMap.congr_fun t z
  have b : e.ad (i x) (i (J x)) ∈ stratum e i 1 :=
    mem_next_stratum x (mem_first_stratum _ _ _)
  have grow (n : ℕ) : ∃ z ∈ stratum e i (n*2), Positive d (P z) := by
    induction n with
    | zero => exact ⟨i x,mem_first_stratum _ _ _,by rw [v]; exact start d⟩
    | succ n ih =>
      obtain ⟨z,k,m⟩ := ih
      rw [show (n+1)*2 = 1+n*2+1 by omega]
      refine ⟨_,H.ad_mem b k,?_⟩
      rw [r,r,v,v]
      exact positive_bracket d m
  obtain ⟨z,k,m⟩ := grow c
  rw [H.higher_zero (by omega : c ≤ c*2),Submodule.mem_bot] at k
  exact positive_ne d m (by rw [k,map_zero])

include d in
theorem excluded (loss : Descent.{w} H Y μ) (rel : Quadratic H Y μ) : False := by
  apply no_lift d
  apply loss.quadratic rel (target d)
  apply d.source.test
  exact fun j => simple d j.property

end QINilpotent.PaperII.LargeMatrix
