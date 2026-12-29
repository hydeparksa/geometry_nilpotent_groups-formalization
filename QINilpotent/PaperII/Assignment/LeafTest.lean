module

public import QINilpotent.PaperII.Assignment.Multiplier

/-! The leaf volume is a homogeneous cycle. Transporting it by a fixed
automorphism leaves the weight unchanged, so there is no need to compare
two choices of volume or two homogeneous dimensions. -/
@[expose] public section
namespace QINilpotent.PaperII.Assignment
open Module Filter Topology Set Metric MeasureTheory Measure NNReal
open scoped ContDiff

open Forms Variation Stratified Retract Homology
variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {n j : ℕ}
    {b' : V ≃ₗ[ℝ] V} {U : L →L[ℝ] L} {E F W : Submodule ℝ V}
    {R : L →L[ℝ] leafSpace e i E} {s : Set (Submodule ℝ V)}

omit [FiniteDimensional ℝ V] in
theorem volume_image (u : Basis (Fin (n+1)) ℝ (leafSpace e i E)) (m : Realises H a A) :
    simple ((A.comp (inclusion e i E)) ∘ u) ∈ cycles e D n (H.leaf E).dimension := by
  have g : GradedMap e D e D A := ⟨bracket m,fun _ hr => graded m hr⟩
  have c : simple u ∈ cycles (H.leafChart E) (H.leaf_invariant E).restrict n
      (H.leaf E).dimension :=
    ⟨volume_cycle (H.leaf E) u,volume_weight (H.leaf E) u⟩
  have eq : simple ((A.comp (inclusion e i E)) ∘ u) =
      Retract.along A _ (includeChain e i E _ (simple u)) := by
    apply ContinuousLinearMap.ext
    intro α
    rfl
  rw [eq]
  exact g.cycle H H (include_cycle c)

theorem Coordinate.test (h : Coordinate H s E R)
    (dim : 2 ≤ finrank ℝ E) (d : b' ∈ fullGroup H.horizontal)
    (t : E.map b'.toLinearMap = F) (perm : ∀ a ∈ fullGroup H.horizontal, F.map a.toLinearMap ∈ s)
    {v : V} (hv : v ∈ E) : detects H F E v := by
  have hd := LinearMap.finrank_le_finrank_of_injective (H.leaf E).injective
  let n := finrank ℝ (leafSpace e i E) - 1
  have hp : 0 < n := by unfold n; omega
  let u := finBasisOfFinrankEq ℝ (leafSpace e i E) (show finrank ℝ (leafSpace e i E) = n+1 by
    unfold n
    omega)
  obtain ⟨U,m⟩ := realisation d
  have hc := volume_image u m
  obtain ⟨cl,w⟩ := h.form u ⟨v,hv⟩
  refine ⟨n,(H.leaf E).dimension - 1,_,_,hc.1,cl,?_,w,fun a A p => ?_⟩
  · rw [Nat.sub_add_cancel (dimension_pos (H.leaf E) u)]
    exact hc.2
  exact h.multiplier u ⟨v,hv⟩ hp m t p (perm a p.mem)

end QINilpotent.PaperII.Assignment
