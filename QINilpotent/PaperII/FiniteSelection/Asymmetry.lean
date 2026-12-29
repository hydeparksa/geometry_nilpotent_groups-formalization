module

public import QINilpotent.PaperII.FiniteSelection.Primitive

/-! The unequal coefficients four and two prevent the two A₂ nodes from being interchanged. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne LastLowering
open scoped Submodule
open Table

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
    {d : Listing (fullGroup H.horizontal) Y μ (Fin 2)}
    {a₀ : Option (Fin 2) → ℤ} {m : Model H W}
    {r₁ r₂ : List (Fin 2)} {a b : Option (Fin 2) → ℤ} {o l : (Fin 2)} {z w : W} {P : Submodule ℝ W}
open Table


theorem Listing.asymmetric (d : Listing (fullGroup H.horizontal) Y μ (Fin 2)) :
    SeparatesNodes (fullGroup H.horizontal) Y (Set.range d.root) (d.loss indexA) := by
  intro X b k
  let g := (mem_Mstar.mp b).1
  have v := d.loss_full (a := indexA) (by decide)
  obtain ⟨i,u⟩ := twist_support d.toChamber d.subset v b k ⟨0,rfl⟩
  obtain ⟨j,w⟩ := twist_support d.toChamber d.subset v b k ⟨1,rfl⟩
  have t := LinearMap.congr_fun k (d.dual 0)
  rw [Listing.loss,Listing.combination,Fin.sum_univ_two] at t
  change (indexA (some 0):ℝ) * g.twist (d.root 0) (d.dual 0) +
    (indexA (some 1):ℝ) * g.twist (d.root 1) (d.dual 0) = _ at t
  rw [show g.twist (d.root 0) = _ from u.symm,show g.twist (d.root 1) = _ from w.symm,
    LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,
    d.dual_value,d.dual_value] at t
  have e : i = 0 ∧ j = 1 := by
    fin_cases i <;> fin_cases j <;> norm_num [indexA,d.dual_value] at t
    decide
  obtain ⟨rfl,rfl⟩ := e
  rintro _ ⟨l,rfl⟩
  fin_cases l
  · exact u.symm
  exact w.symm

end QINilpotent.PaperII.Higher
