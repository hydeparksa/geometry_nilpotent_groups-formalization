module

public import QINilpotent.PaperII.Separation.Conclusion

/-! Recover a measurable parameter from the differential equation.
This step permits arbitrary choices of graph coordinates off the
regular set while retaining the precise measurability in red:rows. -/
@[expose] public section
namespace QINilpotent.PaperII.RowCriterion
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial Fibres Moments Separation

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [FiniteDimensional ℝ L] {F : G → G}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    [FiniteDimensional ℝ V]
    {x : G} {s U W : Set G} {a b f : G → ℝ} {Y : G → V}
    {k l : ℝ≥0} {p : ℕ → G → ℝ}
variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {X : Z →ₗ[ℝ] V →ₗ[ℝ] E} {u : G → Z} {R : G → V →ₗ[ℝ] E} {g : G → E}

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (v : Basis ι ℝ V) (w : Basis κ ℝ E)

theorem coordinates (h : Equation H μ F s X R g u) (k : κ) (y : V) :
    ∃ b : G → ℝ, Measurable b ∧ ∀ᵐ x ∂μ, x ∈ s → b x = w.coord k (X (u x) y) := by
  let l := fun x => diff e i (fun x => w.coord k (g x)) x (H.cofactorField F y x)
  have a : AEMeasurable l μ := (field_local H (H.cofactor_field μ h.law.lip y)
    (lip_coord w h.lip k)).aestronglyMeasurable.aemeasurable
  have b := (signed_local H μ h.law.lip).aestronglyMeasurable.aemeasurable
  have c := ((h.poly.eval y).map (w.coord k)).smooth.continuous.comp h.law.lip.continuous
  let r := fun x => l x / signed e D F x - w.coord k (R (F x) y)
  have m : AEMeasurable r μ := (a.div b).sub c.measurable.aemeasurable
  refine ⟨m.mk r,m.measurable_mk,?_⟩
  filter_upwards [h.cofactor w,h.nonsingular,m.ae_eq_mk] with x t n z hx
  rw [← z]
  simp only [r,l,t hx k y,mul_div_cancel_right₀ _ n,LinearMap.add_apply,map_add,
    add_sub_cancel_right]

include v w in
theorem recover (h : Equation H μ F s X R g u) (z : Function.Injective X) :
    ∃ b : G → Z, StronglyMeasurable b ∧ ∀ᵐ x ∂μ, x ∈ s → b x = u x := by
  let A : Z →ₗ[ℝ] (κ × ι → ℝ) :=
    LinearMap.pi fun r => ((w.coord r.1).comp (LinearMap.applyₗ (v r.2))).comp X
  have j : Function.Injective A := by
    intro x y he
    apply z
    apply v.ext
    intro r
    exact w.ext_elem fun k => congrFun he (k,r)
  obtain ⟨B,hB⟩ := A.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr j)
  choose b m a using fun r : κ × ι => coordinates w h r.1 (v r.2)
  have q : Measurable (fun x r => b r x) := Measurable.of_eval m
  refine ⟨_,B.toContinuousLinearMap.continuous.comp_stronglyMeasurable q.stronglyMeasurable,?_⟩
  filter_upwards [ae_all_iff.mpr a] with x r k
  have t : (fun y => b y x) = A (u x) := funext fun y => r y k
  change B (fun y => b y x) = u x
  rw [t]
  exact LinearMap.congr_fun hB _

end QINilpotent.PaperII.RowCriterion
