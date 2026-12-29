module

public import QINilpotent.PaperII.Euler.Lie

/-! Homogeneous components of a cycle are cycles, and they inherit
its symmetries under graded automorphisms. -/
@[expose] public section
namespace QINilpotent.PaperII.Euler
open Module Filter Topology Set Metric Forms Homology MeasureTheory Measure
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {n j : ℕ}
    {C : Type*} [Group C] [TopologicalSpace C] {A : LinearAction C L}

omit [FiniteDimensional ℝ V]

noncomputable def piece (H : Stratified e D i c) (j : ℕ) (x : Chain L n) : Chain L n :=
  x.comp (project H n j).toContinuousLinearMap

theorem piece_weight (H : Stratified e D i c) (j : ℕ) (x : Chain L n) :
    chainWeight e D j (piece H j x) := by
  intro r hr α
  change x (project H n j (α.compContinuousLinearMap _)) = r^j • x (project H n j α)
  rw [project_scale H j hr,map_smul]

theorem piece_cycle (H : Stratified e D i c) (j : ℕ) {x : Chain L (n+1)} (h : Cycle e x) :
    piece H j x ∈ cycles e D n j := by
  refine ⟨fun α => ?_,piece_weight H j x⟩
  change x (project H _ j (ce e α)) = 0
  rw [project_ce,h]

theorem pieces (H : Stratified e D i c) (x : Chain L n) :
    ∑ j ∈ Finset.range (n*(c+1)+1), piece H j x = x := by
  apply ContinuousLinearMap.ext
  intro α
  rw [show (∑ j ∈ Finset.range (n*(c+1)+1), piece H j x) α =
      ∑ j ∈ Finset.range (n*(c+1)+1), (piece H j x) α from
      map_sum (ContinuousLinearMap.apply ℝ ℝ α) _ _]
  change ∑ j ∈ Finset.range (n*(c+1)+1), x (project H n j α) = x α
  rw [← _root_.map_sum,project_sum]

theorem weight_lower (H : Stratified e D i c) {x : Chain L n}
    (hx : chainWeight e D j x) (h : x ≠ 0) : n ≤ j := by
  by_contra hn
  apply h
  apply ContinuousLinearMap.ext
  intro α
  have hz : project H n j α = 0 := by
    apply tuple_ext H
    intro k v hv
    have le : n ≤ k := by
      obtain ⟨d,_,rfl⟩ := hv
      simp [Finset.sum_add_distrib]
    rw [hv.value H,ite_eq_right (by omega)]
    rfl
  rw [← project_eval H hx,hz,map_zero]
  rfl

theorem Graded.piece_fixed (h : Graded e D A) (H : Stratified e D i c) (j : ℕ)
    {x : Chain L n} (hx : x ∈ (A.chains n).fixed) : piece H j x ∈ (A.chains n).fixed := by
  intro k
  apply ContinuousLinearMap.ext
  intro α
  let f : Form L n →ₗ[ℝ] Form L n :=
    (ContinuousAlternatingMap.compContinuousLinearMapCLM (A.act k)).toLinearMap
  have w : ∀ ⦃l β⦄, formWeight e D l β → formWeight e D l (f β) :=
    fun _ _ hb r hr => hb.scale hr (h.scale k hr)
  change x (project H n j (f α)) = x (project H n j α)
  rw [project_natural H f w]
  exact DFunLike.congr_fun (hx k) _

end QINilpotent.PaperII.Euler
