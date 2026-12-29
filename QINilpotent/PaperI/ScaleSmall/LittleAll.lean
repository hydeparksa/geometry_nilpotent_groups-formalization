module

public import QINilpotent.PaperI.ScaleSmall.Lift

/-! Paper I §2, eq:little for each coordinate of the additive error, with the supremum outside the norm. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ContDiff Pointwise

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {G : Type*} [Group G] {S : Action G (Hilbert μ)}
variable [IsProbabilityMeasure μ] [TopologicalSpace G] [IsTopologicalGroup G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {α : L →ₗ[ℝ] Hilbert μ} (T : Spatial S) (strong : S.Strong) (ha : ∀ a, All (α a))
variable (red : ∀ a, α a ∈ (Space.fixed S ⊤).Wᗮ) [FiniteDimensional ℝ L]
    {c : ℕ} (C : CentralFiltration e c)

include strong

omit [IsProbabilityMeasure μ] [IsTopologicalGroup G] in
theorem integral_continuous : Continuous (Scalar.integral e S α) := by
  let V (u : L × ℝ) := (S.T (e.exp (u.2 • u.1))).comp α.toContinuousLinearMap
  have hc : Continuous V := by
    apply (contDiff_zero (𝕜 := ℝ)).mp
    apply contDiff_clm_apply_iff.mpr
    intro x
    exact contDiff_zero.mpr ((strong (α x)).comp
      (e.exp.continuous.comp (continuous_snd.smul continuous_fst)))
  have hh : Continuous (Function.uncurry (Scalar.segment e S α)) := hc.clm_apply continuous_fst
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hh 0 1).comp e.exp.symm.continuous

include red

omit [IsProbabilityMeasure μ] [IsTopologicalGroup G] [FiniteDimensional ℝ L] in
theorem integral_centred (g : G) : Scalar.integral e S α g ∈ (Space.fixed S ⊤).Wᗮ := by
  apply (Submodule.mem_orthogonal _ _).mpr
  intro y hy
  let x := e.exp.symm g
  have eq (t : ℝ) : ⟪y,Scalar.segment e S α x t⟫ = 0 := by
    rw [Scalar.segment,S.adj,(Space.mem_fixed _ _).mp hy _ (Subgroup.mem_top _)]
    exact (Submodule.mem_orthogonal _ _).mp (red _) _ hy
  change innerSL ℝ y (∫ t : ℝ in 0..1, Scalar.segment e S α x t) = 0
  rw [← (innerSL ℝ y).intervalIntegral_comp_comm
    ((Scalar.segment_cont strong _).intervalIntegrable _ _)]
  simp [eq]

include T ha C

theorem eq_little (ad : Additive S (Scalar.integral e S α)) {B : Set G} (hB : IsCompact B)
    (p : ENNReal) (ht : p ≠ ⊤) :
    Small B (fun g => size p (Scalar.integral e S α g)) := by
  let _ := nilpotent C
  let _ := e.exp.symm.secondCountableTopology
  exact ad.moments T (integral_all T strong ha) (compact_bound T strong ha hB)
    strong (integral_continuous strong) (integral_centred strong red) hB p ht

theorem weak_little (h : Scalar.Closed S e α) {B : Set G} (hB : IsCompact B)
    (p : ENNReal) (ht : p ≠ ⊤) :
    Small B (fun g => size p (Scalar.integral e S α g)) :=
  eq_little T strong ha red C (Scalar.cocycle C strong h) hB p ht

end QINilpotent.PaperI.Scaling
