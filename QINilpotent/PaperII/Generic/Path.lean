module

public import QINilpotent.PaperII.Orbit.CompactOrbit
public import QINilpotent.PaperII.ChartPolynomial.Analytic

/-! Each point of the identity component can be reached along an
analytic curve through the identity. Thus local vanishing in the
exponential chart propagates to the whole component. -/
@[expose] public section
namespace QINilpotent.PaperII.Generic
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Orbit MeasureTheory Measure NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {J : Subgroup (E ≃ₗ[ℝ] E)} {A B X : E →L[ℝ] E} {a : E ≃ₗ[ℝ] E}
    {U T : Submodule ℝ E}

theorem path (h : ClosedGroup J) (p : A ∈ MatrixGroup.principal J) :
    ∃ γ : ℝ → E →L[ℝ] E, AnalyticOnNhd ℝ γ univ ∧ γ 0 = 1 ∧ γ 1 = A ∧
      ∀ t, γ t ∈ MatrixGroup.principal J := by
  refine h.generate (P := fun B => ∃ γ : ℝ → E →L[ℝ] E, AnalyticOnNhd ℝ γ univ ∧
    γ 0 = 1 ∧ γ 1 = B ∧ ∀ t, γ t ∈ MatrixGroup.principal J) ?_ ?_ p
  · exact ⟨fun _ => 1,fun _ _ => analyticAt_const,rfl,rfl,fun _ => principal_one J⟩
  · intro B _ ih X m t
    obtain ⟨γ,b,z,o,r⟩ := ih
    refine ⟨fun s => γ s * flow X (s*t),?_,by simp [z,flow],by simp [o],
      fun s => principal_mul (r s) (h.line_principal m _)⟩
    intro x _
    have a : AnalyticAt ℝ (fun s : ℝ => (s*t) • X) x :=
      (analyticAt_id.mul analyticAt_const).smul analyticAt_const
    exact (b x (mem_univ _)).mul ((exp_analytic _).comp a)

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : (E →L[ℝ] E) → Y}

theorem propagate (h : ClosedGroup J) (p : A ∈ MatrixGroup.principal J)
    (b : AnalyticOnNhd ℝ f univ) (z : ∀ X ∈ alg J, f (exp X) = 0) : f A = 0 := by
  obtain ⟨γ,a,c,d,t⟩ := path h p
  have sm : AnalyticOnNhd ℝ (f ∘ γ) univ :=
    fun x hx => (b _ (mem_univ _)).comp (a x hx)
  have lim : Tendsto γ (𝓝 0) (𝓝 1) := c ▸ (a 0 (mem_univ _)).continuousAt
  have eq : f ∘ γ =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [lim.eventually h.near_exp] with s m
    obtain ⟨X,k,u⟩ := m (principal_sub J (t s))
    rw [Function.comp_apply,← u,z X k]
  rw [← d]
  exact congrFun (sm.eq_of_eventuallyEq (fun _ _ => analyticAt_const) eq) 1

end QINilpotent.PaperII.Generic
