module

public import QINilpotent.PaperII.Projection.Polarisation

/-! Choose one evaluation point for each nonzero polynomial
difference. Almost every compatible functional avoids the
countable collection of hyperplanes obtained in this way. -/
@[expose] public section
namespace QINilpotent.PaperII.Projection
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible
open QINilpotent.PaperII.Fibres ChartPolynomial FiniteType
open QINilpotent.PaperII.Moments
open PlaneCR
open PowerSum Complex Graph
open scoped RealInnerProductSpace

variable {V E Z : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [AddCommGroup Z] [Module ℝ Z]
    {X : Z →ₗ[ℝ] V →ₗ[ℝ] E} {x y : V} {T : ℂ →L[ℝ] V}

theorem generic [FiniteDimensional ℝ E] (S : Submodule ℝ (E →L[ℝ] ℂ))
    [MeasurableSpace S] [BorelSpace S]
    (ν : Measure S) [IsAddHaarMeasure ν] {w : E}
    (h : ∃ ℓ : S, ℓ.val w ≠ 0) : ∀ᵐ ℓ ∂ν, ℓ.val w ≠ 0 := by
  obtain ⟨ℓ,q⟩ := h
  let f : S →L[ℝ] ℂ := (ContinuousLinearMap.apply ℝ ℂ w).comp S.subtypeL
  have a := ContinuousLinearMap.analyticOnNhd (𝕜 := ℝ) (E := S) (F := ℂ) f univ
  have v := ChartPolynomial.nonzero ν (f := f) a (a := ℓ) q
  exact v

section Branches
variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [FiniteDimensional ℝ L] {F : G → G}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    [FiniteDimensional ℝ V]
    {x : G} {s U W : Set G} {a b f : G → ℝ} {Y : G → V}
    {k l : ℝ≥0} {p : ℕ → G → ℝ}
variable {d : Data H μ F s U W} {p q : G → ℝ} {a₀ : ℝ}
variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup Z] [Module ℝ Z]
    {X : Z →ₗ[ℝ] V →ₗ[ℝ] E} {u : G → Z} {R : G → V →ₗ[ℝ] E} {g : G → E}
    {y : V} {A : E →ₗ[ℝ] E} {B : Branch H X R}
    {T : ℂ →L[ℝ] V} {ℓ : E →L[ℝ] ℂ}
open Separation
variable {S : Set (Branch H X R)} {j : S}

omit [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G] in
theorem choose (μ : Measure G) [IsHaarMeasure μ]
    (k : Scaled X) (p : Pair T) (t : S.Countable) (j : S) :
    ∃ ℓ : E →L[ℝ] ℂ, Compatible X T ℓ ∧ ∀ᵐ y ∂μ, SeparatesAt ℓ j y := by
  have : Countable S := t.to_subtype
  have : Nontrivial V := ⟨T 1,0,norm_pos_iff.mp (by rw [p.first]; exact one_pos)⟩
  let A := annihilator X T
  let : MeasurableSpace A := borel A
  have : BorelSpace A := ⟨rfl⟩
  let ν : Measure A := addHaar
  have z : ∀ᵐ ℓ ∂ν, ∀ b : S, b ≠ j →
      (fun y => ℓ.val (b.val.P y - j.val.P y)) ≠ (fun _ => 0) := by
    refine ae_all_iff.mpr fun b => ?_
    by_cases q : b = j
    · exact ae_of_all _ fun _ n => (n q).elim
    have d : b.val.P ≠ j.val.P :=
      fun h => q (Subtype.ext (Separation.unique k.injective h))
    obtain ⟨y,e⟩ := Function.ne_iff.mp d
    filter_upwards [generic A ν (k.separates p (sub_ne_zero.mpr e))] with ℓ a _ g
    exact a (congrFun g y)
  obtain ⟨ℓ,r⟩ := z.exists
  refine ⟨ℓ.val,ℓ.property,ae_all_iff.mpr fun b => ?_⟩
  by_cases q : b = j
  · subst b
    simp
  have u := ((b.val.value.sub j.val.value).map ℓ.val.toLinearMap).ae_ne H μ
    (IsPoly.const e (0 : ℂ)) (r b q)
  filter_upwards [u] with y w
  exact iff_of_false w q

end Branches

end QINilpotent.PaperII.Projection
