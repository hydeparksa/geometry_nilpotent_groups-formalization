module

public import QINilpotent.PaperII.ThreeChain.Definition

/-! The CE boundary of a string triple has just the bracket of its final two entries. -/
@[expose] public section
namespace QINilpotent.PaperII.RankOne
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul Cut LastLowering WallVolume

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {a : V ≃ₗ[ℝ] V} {A B : L →L[ℝ] L} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {p : Fin s → L} {w : Fin s → ℝ} {N : Submodule ℝ L}
    {U W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L} {ρ : Rep (fullGroup H.horizontal) W}
    {z : W}
    {C : Chain L n} {l m : ℕ} {a₁ a₂ a₃ : U}
    {I : Type*} [Fintype I] {b : OrthonormalBasis I ℝ U}
    {F₁ F₂ F₃ : U →ₗ[ℝ] L} {z₁ z₂ z₃ : L} {ξ η ζ : L →L[ℝ] ℝ}

omit [FiniteDimensional ℝ V] in
theorem triple_boundary (H : Stratified e D i c) (a : Form L 2)
    (p : e.ad z₁ z₂ = z₃) (q : e.ad z₁ z₃ = 0) :
    triple z₁ z₂ z₃ (ce e a) = -a ![e.ad z₂ z₃,z₁] := by
  rw [triple_apply,ce_apply H,terms,Fin.sum_univ_two,
    show Finset.Ici (0 : Fin 2) = Finset.univ by decide,Fin.sum_univ_two,
    show Finset.Ici (1 : Fin 2) = {1} by decide,Finset.sum_singleton]
  have rem (i j : Fin 2) (z : L) (p : ![z₁,z₂,z₃] (i.castSucc.succAbove (j.succAbove 0)) = z) :
      j.removeNth (i.castSucc.removeNth ![z₁,z₂,z₃]) = ![z] := by
    funext k
    rw [Subsingleton.elim k 0]
    exact p
  rw [rem 0 0 z₃ rfl,rem 0 1 z₂ rfl,rem 1 1 z₁ rfl]
  change -(((-1:ℤ)^0 • a ![e.ad z₁ z₂,z₃] + (-1:ℤ)^1 • a ![e.ad z₁ z₃,z₂]) +
    (-1:ℤ)^2 • a ![e.ad z₂ z₃,z₁]) = _
  have s : a ![z₃,z₃] = 0 := a.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
  have t : a ![0,z₂] = 0 := a.map_coord_zero 0 rfl
  simp [p,q,s,t]

omit [FiniteDimensional ℝ V] in
theorem three_closed (H : Stratified e D i c) (p : ∀ u, e.ad z₁ (F₁ u) = F₂ u)
    (q : ∀ u, e.ad z₁ (F₂ u) = 0) (h : bracketSum e b F₁ F₂ = 0) :
    Cycle e (three b z₁ F₁ F₂) := by
  intro a
  let l := (simple ![z₁]).comp a.curryLeft
  have t := congrArg l h
  rw [bracketSum,map_sum,map_zero] at t
  simp only [three,sum_apply,triple_boundary H a (p _) (q _),Finset.sum_neg_distrib]
  exact neg_eq_zero.mpr t

end QINilpotent.PaperII.RankOne
