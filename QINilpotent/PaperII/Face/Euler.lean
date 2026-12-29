module

public import QINilpotent.PaperII.Face.LeafAction

/-! Apply the Euler test to the genuine compact stabiliser.
The resulting class is fixed by all components. -/
@[expose] public section
namespace QINilpotent.PaperII.Face
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Representation Forms Homology Euler Stratified Retract Detection Coercivity
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {n j : ℕ}
    {E F : Submodule ℝ V} {P Q X : V →L[ℝ] V} {B : L →L[ℝ] L}
    {T : Submodule ℝ (V →L[ℝ] V)} {Y Z : T} {S R : Set (T →ₗ[ℝ] ℝ)} {r s : ℝ}
    {M : Subgroup (V ≃ₗ[ℝ] V)} {α β μ ν : T →ₗ[ℝ] ℝ}

open MeasureTheory Measure

section
omit [FiniteDimensional ℝ V]

theorem leaf_noncommuting (H : Stratified e D i c) (E : Submodule ℝ V)
    (b : Noncommuting e (i.comp E.subtype)) :
    Noncommuting (H.leafChart E) (leafIncl e i E) := by
  intro x y h z
  apply b x y h
  exact ((included H E).lie (leafIncl e i E x) (leafIncl e i E y)).symm.trans
    (congrArg Subtype.val z)

theorem nonboundary {x : Chain L (n+1)} (a : x ∈ cycles e D n j)
    (b : x ∉ boundaries H n j) : x ∉ LinearMap.range (boundaryMap H (n+1)) := by
  intro k
  have eq : Euler.piece H j x = x := ContinuousLinearMap.ext (project_eval H a.2)
  exact b (eq ▸ piece_boundary H j k)

end

/-- The fixed vector may depend on the group element. The resulting
homology class is common to all components of the stabiliser. -/
theorem leaf_euler_of_fixed (H : Stratified e D i c) (hm : ClosedGroup M)
    (m : M ≤ fullGroup H.horizontal) (fixed : ∀ k : stabiliser M E,
      ∃ v ∈ leafSpace e i E, extend H (matrix k) v = v ∧ v ≠ 0) : LeafClass H M E := by
  obtain ⟨topo,tg,ts,cp,ct⟩ := topology hm E
  let C := stabiliser M E
  let _ : MeasurableSpace C := borel C
  let _ : BorelSpace C := ⟨rfl⟩
  let vol := haarMeasure (⟨⟨univ,isCompact_univ⟩,by simp⟩ : TopologicalSpace.PositiveCompacts C)
  let _ : IsProbabilityMeasure vol := ⟨haarMeasure_self⟩
  obtain ⟨U,hU,r⟩ := leaf_action H m ct
  have vectors (k : C) : ∃ v : leafSpace e i E, v ≠ 0 ∧ U.act k v = v := by
    obtain ⟨v,hv,eq,n⟩ := fixed k
    exact ⟨⟨v,hv⟩,fun h => n (congrArg Subtype.val h),Subtype.ext ((r k _).trans eq)⟩
  obtain ⟨n,j,x,a,hx,f⟩ := fixed_vector_test vol (H.leaf E) hU vectors
  refine ⟨n,x,a.1,nonboundary a hx,?_⟩
  intro k hk s A hA R hR
  let l : C := ⟨k,hk,s⟩
  have eq : R = U.act l := by
    apply ContinuousLinearMap.ext
    intro v
    apply Subtype.ext
    exact (hR v).trans (by rw [r l,show matrix l = operator k from rfl,extend_eq hA])
  rw [eq,show pushChain (U.act l) (n+1) x = x from f l,sub_self x]
  exact Submodule.zero_mem _

theorem leaf_euler (H : Stratified e D i c) (hm : ClosedGroup M)
    (m : M ≤ fullGroup H.horizontal) (hd : 2 ≤ finrank ℝ E)
    (b : Noncommuting e (i.comp E.subtype)) : LeafClass H M E := by
  obtain ⟨topo,tg,ts,cp,ct⟩ := topology hm E
  let C := stabiliser M E
  let _ : MeasurableSpace C := borel C
  let _ : BorelSpace C := ⟨rfl⟩
  obtain ⟨U,hU,r⟩ := leaf_action H m ct
  apply leaf_euler_of_fixed H hm m
  intro k
  obtain ⟨v,hv,hk⟩ := hU.has_fixed_vector haar (H.leaf E) hd (leaf_noncommuting H E b) k
  exact ⟨v,v.property,(r k v).symm.trans (congrArg Subtype.val hk),
    fun z => hv (Subtype.ext z)⟩

end QINilpotent.PaperII.Face
