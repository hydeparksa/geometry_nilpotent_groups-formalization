module

public import QINilpotent.PaperII.Higher.Frame

/-! Apply split:one to the reduction, including a split algebra of rank one. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne
open scoped Submodule

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {a : V ≃ₗ[ℝ] V} {A : V →L[ℝ] V} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {J I : Set (T →ₗ[ℝ] ℝ)}
open MeasureTheory Measure
variable [MeasurableSpace G] [BorelSpace G] {vol : Measure G} [IsHaarMeasure vol]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G] {B : G ≃ G}
variable (r₀ : Reduction.Reduced H vol B)
include r₀

omit [BorelSpace G] [vol.IsHaarMeasure] [SecondCountableTopology G] in
theorem irreducible : Adapted.Irreducible (fullGroup H.horizontal) := by
  obtain ⟨_,hf,hi⟩ := r₀.normal.bilip
  exact r₀.irreducible.full H hf hi

theorem no_test : ¬ positiveTest H (fullGroup H.horizontal) :=
  fun p => CompactCase.failure r₀.normal
    (global_of_tests vol r₀.polar (irreducible r₀) r₀.third (.inr p))

theorem not_single (f : Summit (fullGroup H.horizontal) Y μ x)
    (a : positive (fullGroup H.horizontal) Y = {α})
    (s : Strings.Reduced (fullGroup H.horizontal) α) : False := by
  obtain ⟨d⟩ := RankOne.data f.toChamber a s
  exact CompactCase.failure r₀.normal (d.split_one vol f (irreducible r₀) r₀.third)

omit [BorelSpace G] [vol.IsHaarMeasure] [LocallyCompactSpace G] [IsIsometricSMul G G]
    [SecondCountableTopology G] in
theorem some_node (f : Summit (fullGroup H.horizontal) Y μ x) :
    (nodes (fullGroup H.horizontal) Y).Nonempty := by
  by_contra v
  have t := f.minimal (J := nodes (fullGroup H.horizontal) Y) Subset.rfl le_rfl
    (fun α m => (v ⟨α,m⟩).elim)
  rw [f.whole] at t
  obtain ⟨a,b,c,h⟩ := r₀.third
  obtain ⟨s,rfl⟩ := f.scalar (t (show b ∈ (⊤ : Submodule ℝ V) from trivial))
  obtain ⟨l,rfl⟩ := f.scalar (t (show c ∈ (⊤ : Submodule ℝ V) from trivial))
  rw [H.tensor_eval,map_smul i,map_smul i,map_smul e.ad,smul_apply,map_smul (e.ad (i x)),
    ExpChart.ad_self H.smooth,smul_zero,smul_zero,map_zero] at h
  exact h rfl

theorem from_reduction : ∃ (T : Submodule ℝ (V →L[ℝ] V)) (Y : T) (μ : T →ₗ[ℝ] ℝ)
    (x : V), Frame (fullGroup H.horizontal) Y μ x := by
  obtain ⟨T,Y,μ,g,t,s,l,u⟩ := DerivedSplit.from_reduction r₀
  obtain ⟨x,f⟩ := summit_exists g l
  rcases u with h|⟨α,a,b,_⟩
  · refine ⟨T,Y,μ,x,f,t,s,h,?_⟩
    obtain ⟨α,m⟩ := some_node r₀ f
    by_contra z
    have e : nodes (fullGroup H.horizontal) Y = {α} :=
      Set.Subset.antisymm (fun ⦃β⦄ b => Set.mem_singleton_iff.mpr
        (by by_contra v; exact z ⟨β,b,α,m,v⟩)) (singleton_subset_iff.mpr m)
    have w := line_reduced g.toChamber m.1 (h.lines α m)
    exact not_single r₀ f (only_positive g.toChamber m w (e ▸ g.whole)) w
  exact (not_single r₀ f a b).elim

end QINilpotent.PaperII.Higher
