module

public import QINilpotent.PaperII.PowerSum.Fibre
public import QINilpotent.PaperII.PowerSum.Target

/-! On a fixed commuting plane a projection separating one
branch from all the others forces its signed count to have zero
weak derivatives in that plane. -/
@[expose] public section
namespace QINilpotent.PaperII.PowerSum
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible
open QINilpotent.PaperII.Fibres ChartPolynomial FiniteType
open QINilpotent.PaperII.Moments
open PlaneCR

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
    {T : ℂ →L[ℝ] V} {ℓ : E →L[ℝ] ℂ}
open Complex Separation Graph
variable {S : Set (Branch H X R)} {j : S}

def SeparatesAt (ℓ : E →L[ℝ] ℂ) (j : S) (y : G) : Prop :=
  ∀ a : S, ℓ (a.val.P y - j.val.P y) = 0 ↔ a = j

omit [FiniteDimensional ℝ E] in
theorem fibre (w : Window F U W) (h : Equation H μ F s X R g u)
    (a : ∀ᵐ x ∂μ, x ∈ s → ∃ B ∈ S, g x = B.P (F x) ∧ u x = B.Q (F x))
    (d : ∀ᵐ y ∂μ, SeparatesAt ℓ j y) :
    ∀ᵐ y ∂μ, Matches (fun t : S => ℓ (t.val.P y - j.val.P y)) j
      (fun k => weight F (s ∩ U) (signed e D F)
        (fun x => ℓ (difference F g j.val x) ^ k) y)
      (Area.count F (signed e D F) (piece s F g j.val ∩ U) y) := by
  have t := Area.avoid D h.law.lip (compact w s)
    (a.mono fun _ e m => e m.1)
  filter_upwards [t,d,Area.finite H h.law.lip h.nonsingular (compact w s)] with y p q f
  refine enumerate (a := ℓ ∘ difference F g j.val) _ (fun x m => ⟨m.1.1,m.2⟩) f q ?_
  intro x m b
  obtain ⟨B,hB,k,_⟩ := p x m b
  refine ⟨⟨B,hB⟩,?_,?_⟩
  · simp only [Function.comp_apply,difference,k,b]
  constructor
  · intro l
    have z : g x = j.val.P (F x) := l.1.2
    rw [k,b] at z
    simp [z]
  intro z
  have r := congrArg Subtype.val ((q ⟨B,hB⟩).mp z)
  exact ⟨⟨m.1,k.trans (congrArg (fun C : Branch H X R => C.P (F x)) r)⟩,m.2⟩

theorem slice (w : Window F U W) (h : Equation H μ F s X R g u)
    (t : S.Countable) (a : ∀ᵐ x ∂μ, x ∈ s → ∃ B ∈ S, g x = B.P (F x) ∧ u x = B.Q (F x))
    (p : Flat e i T) (c : Compatible X T ℓ) (d : ∀ᵐ y ∂μ, SeparatesAt ℓ j y)
    (φ : Test e W) (z : ℂ) :
    (∫ y, field e (i (T z)) φ.val y •
      (Area.count F (signed e D F) (piece s F g j.val ∩ U) y : ℂ) ∂μ) = 0 := by
  have : Countable S := t.to_subtype
  have m := h.law.measurable
  have l := h.law.lip
  have b := Separation.measurable m l.continuous h.lip.continuous j.val
  refine stationary H p w.target ?_ (powers w h j.val c) (fun q => target p c q.val j.val)
    (fibre w h a d) ?_ φ z
  · exact fun k => integrable H l h.nonsingular (m.inter w.source.measurableSet)
      (compact w s) (lip_power h j.val ℓ k).continuous
  exact ofRealCLM.integrable_comp (Area.count_integrable H l h.nonsingular
    (b.inter w.source.measurableSet) (compact w _))

end QINilpotent.PaperII.PowerSum
