module

public import QINilpotent.PaperII.GraphLabel.Conclusion

/-! Generic group elements. Use additive Haar measure on the Lie
algebra in exponential coordinates at every centre. These conditions
are dense and can be interchanged with almost-everywhere conditions. -/
@[expose] public section
namespace QINilpotent.PaperII.GenericFrame
open Module Filter Topology Set Metric NNReal Forms MeasureTheory Leaf
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped RealInnerProductSpace InnerProduct ContDiff
open LocalWeights OrbitForms
open MatrixGroup Variation Adapted Orbit

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {J : Subgroup (V ≃ₗ[ℝ] V)} {A B : V →L[ℝ] V} {a : V ≃ₗ[ℝ] V}
    {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {L M : E →L[ℝ] V} {P : V →L[ℝ] W} {R S : Submodule ℝ V}

open NormedSpace MeasureTheory.Measure

noncomputable def chart (A : V →L[ℝ] V) (X : alg J) := A * exp X.val

noncomputable def generic (J : Subgroup (V ≃ₗ[ℝ] V)) : Filter (V →L[ℝ] V) :=
  let : MeasurableSpace (alg J) := borel (alg J)
  have : BorelSpace (alg J) := ⟨rfl⟩
  ⨆ A ∈ MatrixGroup.principal J,
    Filter.map (chart (J := J) A) (ae Measure.addHaar)

theorem analytic (A : V →L[ℝ] V) : AnalyticOnNhd ℝ (chart (J := J) A) univ :=
  fun X _ => analyticAt_const.mul ((exp_analytic _).comp
    (show AnalyticAt ℝ (fun Y : alg J => Y.val) X from
      ContinuousLinearMap.analyticAt (𝕜 := ℝ) (alg J).subtypeL X))

theorem mem (j : ClosedGroup J) : ∀ᶠ A in generic J, A ∈ MatrixGroup.principal J := by
  let : MeasurableSpace (alg J) := borel (alg J)
  have : BorelSpace (alg J) := ⟨rfl⟩
  simp only [generic,eventually_iSup,eventually_map]
  intro A a
  filter_upwards with X using principal_mul a (j.exp_principal X.property)

theorem dense {p : (V →L[ℝ] V) → Prop} (h : ∀ᶠ A in generic J, p A) :
    MatrixGroup.principal J ⊆ closure {A | p A} := by
  let : MeasurableSpace (alg J) := borel (alg J)
  have : BorelSpace (alg J) := ⟨rfl⟩
  simp only [generic,eventually_iSup,eventually_map] at h
  intro A a
  have t := continuousOn_univ.mp (analytic (J := J) A).continuousOn
  exact closure_mono (image_preimage_subset _ _) (image_closure_subset_closure_image t
    ⟨0,Measure.dense_of_ae (h A a) 0,by simp [chart]⟩)

instance (J : Subgroup (V ≃ₗ[ℝ] V)) : (generic J).NeBot := by
  rw [neBot_iff]
  intro h
  have t : ∀ᶠ A in generic J, False := by simp [h]
  simpa using dense t (MatrixGroup.principal_one J)

omit [FiniteDimensional ℝ W] in
theorem nonzero (j : ClosedGroup J) {f : (V →L[ℝ] V) → W} (s : AnalyticOnNhd ℝ f univ)
    (a : A ∈ MatrixGroup.principal J) (t : f A ≠ 0) : ∀ᶠ B in generic J, f B ≠ 0 := by
  let : MeasurableSpace (alg J) := borel (alg J)
  have : BorelSpace (alg J) := ⟨rfl⟩
  simp only [generic,eventually_iSup,eventually_map]
  intro B b
  obtain ⟨X,r⟩ := Generic.at_centre j b s ⟨A,a,t⟩
  exact ChartPolynomial.nonzero (f := f ∘ chart B) Measure.addHaar
    (fun Y y => (s _ (mem_univ _)).comp (analytic B Y y)) r

theorem exchange {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [SFinite μ]
    [MeasurableSpace (V →L[ℝ] V)] [BorelSpace (V →L[ℝ] V)] {p : Z → (V →L[ℝ] V) → Prop}
    (m : MeasurableSet {z : Z × (V →L[ℝ] V) | p z.1 z.2})
    (s : ∀ᵐ z ∂μ, ∀ᶠ A in generic J, p z A) : ∀ᶠ A in generic J, ∀ᵐ z ∂μ, p z A := by
  let : MeasurableSpace (alg J) := borel (alg J)
  have : BorelSpace (alg J) := ⟨rfl⟩
  simp only [generic,eventually_iSup,eventually_map] at s ⊢
  intro A a
  have t := continuousOn_univ.mp (analytic (J := J) A).continuousOn
  exact (ae_ae_comm (p := fun z X => p z (chart A X))
    (m.preimage (measurable_fst.prodMk (t.measurable.comp measurable_snd)))).mp
    (s.mono fun _ h => h A a)

end QINilpotent.PaperII.GenericFrame
