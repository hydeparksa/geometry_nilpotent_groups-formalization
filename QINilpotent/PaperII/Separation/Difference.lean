module

public import QINilpotent.PaperII.Separation.Linearity

/-! Subtract one fixed polynomial branch. The forcing term cancels.
We use two kinds of coincidence sets, for a projected difference and
for the full difference. -/
@[expose] public section
namespace QINilpotent.PaperII.Separation
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible
open QINilpotent.PaperII.Fibres ChartPolynomial FiniteType
open QINilpotent.PaperII.Moments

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
variable {d : Data H μ F s U W} {p q : G → ℝ} {a₀ : ℝ}
variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup Z] [Module ℝ Z]
    {X : Z →ₗ[ℝ] V →ₗ[ℝ] E} {u : G → Z} {R : G → V →ₗ[ℝ] E} {g : G → E}
    {y : V} {A : E →ₗ[ℝ] E} {B : Branch H X R}

def difference (F : G → G) (g : G → E) (B : Branch H X R) (x : G) := g x - B.P (F x)

def piece (s : Set G) (F : G → G) (g : G → E) (B : Branch H X R) :=
  s ∩ {x | g x = B.P (F x)}

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [IsHaarMeasure μ]
    [FiniteDimensional ℝ E] in
theorem lip (hf : LocallyLipschitz F) (hg : LocallyLipschitz g) (B : Branch H X R) :
    LocallyLipschitz (difference F g B) :=
  hg.sub ((B.value.local H).comp hf)

omit [FiniteDimensional ℝ E] [LocallyCompactSpace G] [SecondCountableTopology G]
    [IsHaarMeasure μ] [IsIsometricSMul G G] in
theorem measurable (m : MeasurableSet s) (cf : Continuous F) (cg : Continuous g)
    (B : Branch H X R) : MeasurableSet (piece s F g B) :=
  m.inter (isClosed_eq cg (B.value.continuous.comp cf)).measurableSet

theorem derivative (h : Equation H μ F s X R g u) (B : Branch H X R) :
    ∀ᵐ x ∂μ, x ∈ s → ∀ v, Admissible.diff e i (difference F g B) x v =
      X (u x - B.Q (F x)) (H.pansuBlock F x v) := by
  have t := (B.value.local H).comp h.law.lip
  filter_upwards [h.identity,diff_sub H μ h.lip t,H.ae_pansu μ h.law.lip] with x a b p
  intro m v
  have k : Admissible.diff e i (B.P ∘ F) x =
      (Admissible.diff e i B.P (F x)).comp (H.pansuBlock F x) := by
    rw [diff_pansu H h.law.lip p B.value.smooth,diff_smooth (stratifiedLaw H) i B.value.smooth]
    rfl
  change Admissible.diff e i (fun x => g x - (B.P ∘ F) x) x v = _
  rw [b,a m,k,B.identity,map_sub]
  simp only [LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.add_apply,add_sub_add_right_eq_sub]

theorem projected_derivative (h : Equation H μ F s X R g u) (B : Branch H X R) (A : E →ₗ[ℝ] E) :
    ∀ᵐ x ∂μ, x ∈ s → ∀ v,
      Admissible.diff e i (A ∘ difference F g B) x (H.cofactorField F v x) =
        signed e D F x • A (X (u x - B.Q (F x)) v) := by
  have t := chain H μ (lip h.law.lip h.lip B) A.toContinuousLinearMap.differentiable
  filter_upwards [derivative h B,t] with x a b
  intro m v
  change Admissible.diff e i (A.toContinuousLinearMap ∘ difference F g B) x _ = _
  rw [b,ContinuousLinearMap.fderiv,LinearMap.comp_apply,a m,H.block_cofactor h.law.lip,map_smul,
    map_smul]
  rfl

end QINilpotent.PaperII.Separation
