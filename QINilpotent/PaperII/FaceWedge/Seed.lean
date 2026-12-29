module

public import QINilpotent.PaperII.FaceCut.Doubling

/-! The two neutral cycles needed below. A scalar always suffices for even volume degree. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne LastLowering
open scoped Submodule
open Cut WallClass

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A : V →L[ℝ] V} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {J I : Set (T →ₗ[ℝ] ℝ)}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L} {C : Chain L n} {N : Submodule ℝ L}
    {ι : Type*} [DecidableEq ι] [Fintype ι] {d : Listing (fullGroup H.horizontal) Y μ ι}
    {a₀ : Option ι → ℤ} {m : Model H W}
    {r₁ r₂ : List ι} {a b : Option ι → ℤ} {o l : ι} {z w : W} {P : Submodule ℝ W}
    {p : Ramp ι} {F₀ : Finset (Option ι → ℤ)}

structure Seed (d : Listing (fullGroup H.horizontal) Y μ ι) (p : Ramp ι)
    (a : Option ι → ℤ) (C : Chain L n) : Prop where
  cycle : C ∈ cyclesOn H (d.zeroBand p) n
  live : C ∉ boundsOn H (d.zeroBand p) n
  degree : ∀ r : ℝ, 0 < r → pushChain (D.linear e r) n C = (r^(a none).toNat) • C
  eigen : ∀ Z : T, pushChain (extend H (flow Z.val 1)) n C =
    Real.exp (d.character a Z) • C
  highest : ∀ (o : ι) (t : ℝ) (b : Basis (Fin (finrank ℝ (d.plus p))) ℝ (d.plus p)),
    pile n ((d.plus p).subtype ∘ b) (pushChain (extend H (flow ((d.lower o)†) t)) n C) =
      pile n ((d.plus p).subtype ∘ b) C

omit [DecidableEq ι] in
theorem scalar (d : Listing (fullGroup H.horizontal) Y μ ι) (p : Ramp ι) :
    Seed d p 0 (WallClass.empty L) where
  cycle := empty_cycle H _
  live := empty_live H _
  degree r _ := by simp [WallClass.empty_fixed]
  eigen Z := by simp [WallClass.empty_fixed,Listing.character,Listing.loss,Listing.combination]
  highest _ _ _ := by rw [WallClass.empty_fixed]

theorem saturated {M : Submodule ℝ L} (b : Basis (Fin (finrank ℝ M)) ℝ M)
    (h : u - v ∈ M) :
    pile 1 (M.subtype ∘ b) (insertAt 0 u (WallClass.empty L)) =
      pile 1 (M.subtype ∘ b) (insertAt 0 v (WallClass.empty L)) := by
  have t := pile_mem (p := M.subtype ∘ b) (fun j => (b j).property)
    (insert_mem h (show WallClass.empty L ∈ part M 0 by rw [part_zero]; trivial))
  rw [part_above (by omega : finrank ℝ M < 1 + finrank ℝ M),Submodule.mem_bot] at t
  conv => lhs; rw [← sub_add_cancel u v,insert_add,map_add,t,zero_add]

end QINilpotent.PaperII.Higher
