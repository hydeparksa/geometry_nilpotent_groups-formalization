module

public import QINilpotent.PaperII.Assignment.Detection
public import QINilpotent.PaperII.Assignment.Volume
public import QINilpotent.PaperII.Retract.Injection
public import QINilpotent.PaperII.Forms.Unimodular

/-! A graded coordinate retraction is the identity on the chosen leaf
and vanishes on the other horizontal summands. The second property
extends to their generated algebras. -/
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

structure Coordinate (H : Stratified e D i c) (s : Set (Submodule ℝ V))
    (E : Submodule ℝ V) (R : L →L[ℝ] leafSpace e i E) : Prop where
  graded : GradedMap e D (H.leafChart E) (H.leaf_invariant E).restrict R
  retract : ∀ x : leafSpace e i E, R x.val = x
  kill : ∀ W ∈ s, W ≠ E → ∀ v ∈ W, R (i v) = 0

omit [FiniteDimensional ℝ V] in
theorem Coordinate.zero (h : Coordinate H s E R) (hw : W ∈ s) (ne : W ≠ E)
    {z : L} (hz : z ∈ leafSpace e i W) : R z = 0 := by
  have le : leafSpace e i W ≤ LinearMap.ker R.toLinearMap := by
    refine iSup_le (stratum_le ?_ ?_)
    · intro v
      exact LinearMap.mem_ker.mpr (h.kill W hw ne v.val v.property)
    · intro v y hy
      change R (e.ad _ _) = 0
      rw [h.graded.lie,show R y = 0 from hy,map_zero]
  exact le hz

omit [FiniteDimensional ℝ V] in
theorem Coordinate.form (h : Coordinate H s E R)
    (u : Basis (Fin (n+1)) ℝ (leafSpace e i E)) (v : E) :
    let α := (interior u (leafIncl e i E v)).compContinuousLinearMap R
    Closed e α ∧ formWeight e D ((H.leaf E).dimension - 1) α := by
  dsimp only
  constructor
  · rw [Closed,ce_pull_between H (H.leaf E) h.graded.lie,
      show ce _ _ = 0 from top_closed (H.leaf E) u (interior u (leafIncl e i E v))]
    rfl
  · intro r hr
    apply ContinuousAlternatingMap.ext
    intro w
    have eq := congrArg (simple (R ∘ w)) (interior_weight (H.leaf E) u v r hr)
    simp only [simple_apply,ContinuousAlternatingMap.compContinuousLinearMap_apply,
      Function.comp_def,smul_apply,h.graded.scale hr] at eq ⊢
    exact eq

omit [FiniteDimensional ℝ V] in
theorem linear_injective (h : Realises H a A) : Function.Injective A := by
  obtain ⟨U,_,k⟩ := h
  intro x y he
  exact e.exp.injective (U.injective ((k x).symm.trans ((congrArg e.exp he).trans (k y))))

end QINilpotent.PaperII.Assignment
