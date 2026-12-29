module

public import QINilpotent.PaperII.ShortAtom.Selection

/-! Analyticity and Fubini identify generic scalar levels with the simultaneous levels of all readings. The representative may be fixed after the scalar atom has been selected. -/
@[expose] public section
namespace QINilpotent.PaperII.ShortDirectional
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff

variable {E S Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [MeasurableSpace S] [BorelSpace S] (ν : Measure S) [IsAddHaarMeasure ν]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] {μ : Measure Y} [SFinite μ]
    {l : S → (E →L[ℝ] ℝ)} {g f : Y → E}

def joint (l : S → (E →L[ℝ] ℝ)) (u v : E) := ∀ t, l t u = l t v

omit [SecondCountableTopology Y] in
theorem generic (p : AnalyticOnNhd ℝ l univ) (m : Continuous g) (k : Continuous f) :
    ∀ᵐ t ∂ν, ∀ᵐ y ∂μ, l t (g y) = l t (f y) ↔ joint l (g y) (f y) := by
  have c := continuousOn_univ.mp p.continuousOn
  have u : ∀ᵐ y ∂μ, ∀ᵐ t ∂ν, l t (g y) ≠ l t (f y) ∨ joint l (g y) (f y) := by
    refine ae_of_all _ fun y => ?_
    by_cases q : joint l (g y) (f y)
    · exact ae_of_all _ fun _ => .inr q
    unfold joint at q
    push Not at q
    obtain ⟨t,n⟩ := q
    have d : AnalyticOnNhd ℝ (fun r => l r (g y) - l r (f y)) univ := fun z b =>
      (((ContinuousLinearMap.apply ℝ ℝ (g y)).analyticAt _).comp (p z b)).sub
        (((ContinuousLinearMap.apply ℝ ℝ (f y)).analyticAt _).comp (p z b))
    filter_upwards [ChartPolynomial.nonzero ν d (sub_ne_zero.mpr n)] with x w
    exact .inl (sub_ne_zero.mp w)
  have o : IsOpen {z : Y × S | l z.2 (g z.1) ≠ l z.2 (f z.1)} :=
    isOpen_ne_fun ((c.comp continuous_snd).clm_apply (m.comp continuous_fst))
      ((c.comp continuous_snd).clm_apply (k.comp continuous_fst))
  have b : IsClosed {z : Y × S | joint l (g z.1) (f z.1)} := by
    simp only [joint,ofPred_forall]
    exact isClosed_iInter fun r => isClosed_eq ((l r).continuous.comp (m.comp continuous_fst))
      ((l r).continuous.comp (k.comp continuous_fst))
  have r := (ae_ae_comm (p := fun y t => l t (g y) ≠ l t (f y) ∨ joint l (g y) (f y))
    (o.measurableSet.union b.measurableSet)).mp u
  filter_upwards [r] with t a
  filter_upwards [a] with y q
  exact ⟨fun h => q.resolve_left (not_not.mpr h),fun h => h t⟩

theorem generic_pairs (p : AnalyticOnNhd ℝ l univ) (m : Continuous g) :
    ∀ᵐ t ∂ν, ∀ᵐ y ∂μ, ∀ᵐ z ∂μ, l t (g z) = l t (g y) ↔ joint l (g z) (g y) := by
  filter_upwards [generic ν (μ := μ.prod μ) p (m.comp continuous_snd) (m.comp continuous_fst)]
    with _ h using ae_ae_of_ae_prod h

end QINilpotent.PaperII.ShortDirectional
