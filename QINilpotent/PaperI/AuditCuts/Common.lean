module

public import QINilpotent.PaperI.AuditCuts.Projection

/-! Every scalar cut in the introduction is admissible. Projecting the form first removes the need to assume exactness for non-centred forms. -/
@[expose] public section
namespace QINilpotent.PaperI.Cuts
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω L : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {P : ℕ → Hilbert μ →L[ℝ] Hilbert μ}

omit [IsProbabilityMeasure μ] in
theorem Scalar.Closed.project {α : L →ₗ[ℝ] Hilbert μ} (h : Scalar.Closed S e α)
    (law : smoothLaw e) (M : Space S) : Scalar.Closed S e (M.P.toLinearMap.comp α) := by
  intro a b u hu
  have t := h a b _ (Action.smooth_proj hu M)
  simp only [Action.d_proj law hu M] at t
  simpa only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, M.symm] using t

theorem ScalarCuts.common (h : ScalarCuts e S P) (hS : Stationary S) (law : smoothLaw e) :
    Common e h.space := by
  constructor
  · intro j
    constructor
    · intro v hv
      apply (Submodule.mem_orthogonal _ _).mpr
      intro w hw
      obtain ⟨r,rfl⟩ := hS.ergodic w hw
      rw [real_inner_smul_left,← (h.mem j v).mp hv,← h.symm,h.kill,inner_zero_left,mul_zero]
    · intro α hα
      have hh := hα.project law (h.space j)
      rw [h.projection] at hh
      obtain ⟨u,hu,hd⟩ := h.solve j _ hh (fun a => by
        change (∫ o, P j (α a) o ∂μ) = 0
        rw [expectation,← h.symm,h.kill,inner_zero_left])
      exact ⟨u,(h.mem _ _).mpr hu,fun a => by
        rw [h.projection]
        simpa only [LinearMap.comp_apply,ContinuousLinearMap.coe_coe,h.proj] using hd a⟩
  · intro v
    simp_rw [h.projection,fixed_average hS]
    exact h.strong v

theorem Common.scalarCuts {M : ℕ → Space S} (h : Common e M) (hS : Stationary S) :
    ScalarCuts e S (fun j => (M j).P) := by
  refine ⟨fun j v => (M j).eq ((M j).mem _),fun j => (M j).symm,fun j => (M j).comm,
    fun j => (M j).kill ?_,fun v => ?_,fun j α hα _ => ?_⟩
  · apply (Submodule.mem_orthogonal _ _).mpr
    intro w hw
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).mp ((h.cut j).free hw) _
      ((Space.mem_fixed _ _).mpr (fun g _ => hS.fixed g))
  · rw [← fixed_average hS]
    exact h.strong v
  · obtain ⟨u,hu,hd⟩ := (h.cut j).solve α hα
    exact ⟨u,(M j).eq hu,hd⟩

theorem exists_scalarCuts [FiniteDimensional ℝ L] {c : ℕ} (C : CentralFiltration e c)
    (hS : Stationary S) (st : S.Strong) : ∃ P, ScalarCuts e S P := by
  obtain ⟨M,h⟩ := exists_common C st
  exact ⟨_,h.scalarCuts hS⟩

end QINilpotent.PaperI.Cuts
