module

public import QINilpotent.PaperII.Homology.Projector

/-! The annihilator used for the orthogonal quotient is precisely
the image of the Chevalley–Eilenberg boundary in the same weight. -/
@[expose] public section
namespace QINilpotent.PaperII.Homology
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Representation Forms Cartan
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {n j : ℕ}

noncomputable def boundaryMap (H : Stratified e D i c) (n : ℕ) :
    Chain L (n+1) →ₗ[ℝ] Chain L n :=
  LinearMap.toContinuousLinearMap.toLinearMap.comp
    ((differential H n).dualMap.comp LinearMap.toContinuousLinearMap.symm.toLinearMap)

omit [FiniteDimensional ℝ V]

theorem boundary_apply (H : Stratified e D i c) (B : Chain L (n+1)) (α : Form L n) :
    boundaryMap H n B α = B (ce e α) := rfl

theorem cycle_iff (H : Stratified e D i c) {C : Chain L (n+1)} :
    Cycle e C ↔ boundaryMap H n C = 0 :=
  ⟨fun h => ContinuousLinearMap.ext h,fun h α => DFunLike.congr_fun h α⟩

theorem boundary_cycle (H : Stratified e D i c) (B : Chain L (n+2)) :
    Cycle e (boundaryMap H (n+1) B) := by
  intro α
  rw [boundary_apply,show ce e (ce e α) = 0 from ce_closed H α,map_zero]

theorem boundary_weight (H : Stratified e D i c) {B : Chain L (n+1)}
    (h : chainWeight e D j B) : chainWeight e D j (boundaryMap H n B) := by
  intro r hr α
  rw [boundary_apply,ce_pull H (H.linear_ad hr),h r hr,boundary_apply]

theorem boundary_of_annihilator (H : Stratified e D i c) {C : Chain L n}
    (h : ∀ α, Closed e α → C α = 0) : ∃ B, boundaryMap H n B = C := by
  have hc : C.toLinearMap ∈ LinearMap.range (differential H n).dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker]
    exact (Submodule.mem_dualAnnihilator _).mpr h
  obtain ⟨B,hB⟩ := hc
  exact ⟨B.toContinuousLinearMap,ContinuousLinearMap.ext fun α => LinearMap.congr_fun hB α⟩

theorem boundaries_iff {C : Chain L (n+1)} :
    C ∈ boundaries H n j ↔ ∃ B : Chain L (n+2), chainWeight e D j B ∧
      boundaryMap H (n+1) B = C := by
  constructor
  · intro h
    obtain ⟨B,hB⟩ := boundary_of_annihilator H (C := C) (fun α a => by
      rw [← project_eval H h.1.2 α]
      exact annihilates h (project_closed H j a) (project_weight H j α))
    refine ⟨B.comp (project H (n+2) j).toContinuousLinearMap,?_,?_⟩
    · intro r hr α
      change B (project H (n+2) j (α.compContinuousLinearMap _)) = r^j • B (project H _ j α)
      rw [project_scale H j hr,map_smul]
    · apply ContinuousLinearMap.ext
      intro α
      change B (project H (n+2) j (ce e α)) = C α
      rw [project_ce H,← boundary_apply H,hB,project_eval H h.1.2]
  · rintro ⟨B,w,rfl⟩
    refine ⟨⟨boundary_cycle H B,boundary_weight H w⟩,LinearMap.mem_ker.mpr ?_⟩
    apply LinearMap.ext
    intro α
    change B (ce e α.val) = 0
    rw [show ce e α.val = 0 from α.property.1,map_zero]

end QINilpotent.PaperII.Homology
