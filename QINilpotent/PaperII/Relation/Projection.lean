module

public import QINilpotent.PaperII.Relation.Constant
public import QINilpotent.PaperII.Relation.Real

/-! The coordinate projection of a direct decomposition
acts on the image of a summand by its assignment indicator. -/
@[expose] public section
namespace QINilpotent.PaperII.Relation
open Module Filter Topology Set Metric Weak Forms MeasureTheory NNReal
open MeasureTheory.Measure (IsHaarMeasure)
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
    {ξ η ζ : V →L[ℝ] ℝ} {C : Form V 2 →L[ℝ] ℂ}
    {A : V →ₗ[ℝ] V} {J K : V →L[ℝ] V} {a : G → ℂ}
    {P : L →L[ℝ] L} {b χ : G → ℝ} {x y : G}
variable {ι : Type*} {R : ι → Submodule ℝ V} {j d : ι} {E F : Submodule ℝ V}
    {v : V} {z : Chain V 2}

structure Decomposition (P : Horizontal e D V) (R : ι → Submodule ℝ V) : Prop where
  ind : iSupIndep R
  total : ⨆ j, R j = ⊤
  perm : ∀ j, ∀ b ∈ fullGroup P, ∃ d, (R j).map b.toLinearMap = R d

omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] in
theorem Decomposition.projection {P : Horizontal e D V} (r : Decomposition P R) (d : ι) :
    ∃ J : V →L[ℝ] V, (∀ v ∈ R d, J v = v) ∧ ∀ j, j ≠ d → ∀ v ∈ R j, J v = 0 := by
  let Q := ⨆ j, ⨆ _ : j ≠ d, R j
  have t : IsCompl (R d) Q := by
    refine ⟨r.ind d,codisjoint_iff.mpr (top_unique ?_)⟩
    rw [← r.total]
    apply iSup_le
    intro j
    by_cases h : j = d
    · rw [h]; exact le_sup_left
    exact (le_iSup₂ (f := fun j (_ : j ≠ d) => R j) j h).trans le_sup_right
  refine ⟨((R d).projection Q t).toContinuousLinearMap,fun _ h =>
    Submodule.projection_apply_of_mem_left t h,?_⟩
  intro j hj v hv
  exact (Submodule.projection_apply_eq_zero_iff t).mpr
    ((le_iSup₂ (f := fun j (_ : j ≠ d) => R j) j hj) hv)

open Classical in
noncomputable def flag (F : Submodule ℝ V) (v : V) : ℝ := if v ∈ F then 1 else 0

omit [FiniteDimensional ℝ V] in
theorem flag_ne (v : V) : flag F v ≠ 0 ↔ v ∈ F := by
  classical
  by_cases h : v ∈ F <;> simp [flag,h]

omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] in
theorem flag_correct {P : Horizontal e D V} (r : Decomposition P R)
    (hv : v ∈ R j) (nv : v ≠ 0) {b : V ≃ₗ[ℝ] V} (mb : b ∈ fullGroup P) (d : ι) :
    flag (R d) (b v) ≠ 0 ↔ (R j).map b.toLinearMap = R d := by
  rw [flag_ne]
  have h : b v ∈ (R j).map b.toLinearMap := ⟨v,hv,rfl⟩
  obtain ⟨k,t⟩ := r.perm _ _ mb
  rw [t] at h ⊢
  refine ⟨fun f => ?_,fun eq => eq ▸ h⟩
  by_cases m : k = d
  · rw [m]
  exact ((map_ne_zero_iff b b.injective).mpr nv
    (Submodule.disjoint_def.mp (r.ind.pairwiseDisjoint m) _ h f)).elim

end QINilpotent.PaperII.Relation
