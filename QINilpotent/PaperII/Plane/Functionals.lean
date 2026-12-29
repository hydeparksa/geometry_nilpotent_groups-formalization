module

public import QINilpotent.PaperII.Plane.Wedge

/-! A dense sequence in the real dual supplies projections
separating every finite subset at once. One may therefore
avoid a measurability argument for pairs of points in a fibre. -/
@[expose] public section
namespace QINilpotent.PaperII.Plane
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial
open QINilpotent.PaperII.Fibres Graph PlaneCR Complex
open scoped RealInnerProductSpace InnerProduct
open Hankel

variable {h a : ℂ → ℂ} {s : Set ℂ} {x y z : ℂ} {A : ℂ →L[ℝ] ℂ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ → E}
variable [FiniteDimensional ℝ E] {J : E →L[ℝ] E} {ξ η : E →L[ℝ] ℝ}

noncomputable def project (J : E →L[ℝ] E) (ξ : E →L[ℝ] ℝ) : E →L[ℝ] ℂ :=
  ofRealCLM.comp ξ - I • ofRealCLM.comp (ξ.comp J)

omit [FiniteDimensional ℝ E] in
theorem real (J : E →L[ℝ] E) (ξ : E →L[ℝ] ℝ) (v : E) :
    (project J ξ v).re = ξ v := by simp [project]

omit [FiniteDimensional ℝ E] in
theorem rotate (j : ∀ v, J (J v) = -v) (ξ : E →L[ℝ] ℝ) (v : E) :
    project J ξ (J v) = I * project J ξ v := by
  unfold project
  apply Complex.ext <;> simp [j]

theorem avoid (ν : Measure (E →L[ℝ] ℝ)) [IsAddHaarMeasure ν]
    {v : E} (n : v ≠ 0) : ∀ᵐ ξ ∂ν, ξ v ≠ 0 := by
  obtain ⟨l,h⟩ := Module.Projective.exists_dual_ne_zero ℝ n
  let t := ContinuousLinearMap.apply ℝ ℝ v
  have b := ContinuousLinearMap.analyticOnNhd (𝕜 := ℝ) (E := E →L[ℝ] ℝ) (F := ℝ) t univ
  exact ChartPolynomial.nonzero ν (f := t) b (a := l.toContinuousLinearMap) h

open TopologicalSpace

noncomputable def sequence (J : E →L[ℝ] E) (f : ℂ → E) (n : ℕ) :=
  project J (denseSeq (E →L[ℝ] ℝ) n) ∘ f

theorem separating (J : E →L[ℝ] E) (b : Function.Injective f) :
    Separating (sequence J f) := by
  intro S s
  let D := (fun x : ℂ × ℂ => f x.1 - f x.2) '' ((S ×ˢ S) \ {p | p.1 = p.2})
  have d : D.Finite := ((s.prod s).sdiff).image _
  have n : ∀ v ∈ D, v ≠ 0 := by
    rintro _ ⟨⟨x,y⟩,⟨_,q⟩,rfl⟩
    exact sub_ne_zero.mpr (fun k => q (b k))
  let U := ⋂ v ∈ D, {ξ : E →L[ℝ] ℝ | ξ v ≠ 0}
  have o : IsOpen U := d.isOpen_biInter fun v _ =>
    (isClosed_eq (ContinuousLinearMap.apply ℝ ℝ v).continuous continuous_const).isOpen_compl
  have t : U.Nonempty := by
    let ν : Measure (E →L[ℝ] ℝ) := addHaar
    obtain ⟨ξ,h⟩ := ((ae_ball_iff d.countable).mpr (fun v m => avoid ν (n v m))).exists
    exact ⟨ξ,mem_iInter₂.mpr h⟩
  obtain ⟨j,h⟩ := (denseRange_denseSeq _).exists_mem_open o t
  refine ⟨j,fun x u y v p => ?_⟩
  have z := congrArg Complex.re p
  simp only [sequence,Function.comp_apply,real] at z
  by_contra e
  exact mem_iInter₂.mp h _ ⟨(x,y),⟨⟨u,v⟩,e⟩,rfl⟩ (by rw [map_sub,z,sub_self])

def Good (f : ℂ → E) (ξ : E →L[ℝ] ℝ) : Prop :=
  ∀ᵐ x, ξ (fderiv ℝ f x 1) ≠ 0

theorem generic (ν : Measure (E →L[ℝ] ℝ)) [IsAddHaarMeasure ν]
    (k : ∀ᵐ x, fderiv ℝ f x 1 ≠ 0) : ∀ᵐ ξ ∂ν, Good f ξ := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have a : Continuous (fun p : (E →L[ℝ] ℝ) × E => p.1 p.2) := by fun_prop
  have b : Measurable (fun x => fderiv ℝ f x 1) :=
    (ContinuousLinearMap.apply ℝ E (1 : ℂ)).continuous.measurable.comp (measurable_fderiv ℝ f)
  have m : MeasurableSet {p : ℂ × (E →L[ℝ] ℝ) | p.2 (fderiv ℝ f p.1 1) ≠ 0} :=
    (measurableSet_eq_fun
      (a.measurable.comp (measurable_snd.prodMk (b.comp measurable_fst))) measurable_const).compl
  exact (ae_ae_comm (p := fun x (ξ : E →L[ℝ] ℝ) => ξ (fderiv ℝ f x 1) ≠ 0) m).mp
    (k.mono fun _ n => avoid ν n)

theorem shift (k : ∀ᵐ x, fderiv ℝ f x 1 ≠ 0) (ξ : E →L[ℝ] ℝ) :
    ∃ η, Good f (η + ξ) ∧ Good f η := by
  let ν : Measure (E →L[ℝ] ℝ) := addHaar
  have t := generic ν k
  exact (((quasiMeasurePreserving_add_right ν ξ).ae t).and t).exists

end QINilpotent.PaperII.Plane
