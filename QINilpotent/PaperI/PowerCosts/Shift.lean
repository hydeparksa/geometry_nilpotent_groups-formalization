module

public import QINilpotent.PaperI.PowerCosts.Cubic

/-! A stationary field is paid at height zero. Multiplying it by an additive coordinate costs only the longest letter. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure

variable {Ω G L U : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {σ : DyadicLaw G} [AddCommGroup U] [Module ℝ U]
    {S : Action G (Hilbert μ)} {X : L} {a s v w d : ℝ} {T : Triple U ℝ} {R : Potential S T}
    {B : Coefficients Ω U} 
    {l m p : Dual ℝ U}
variable [IsProbabilityMeasure μ] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    {ν : Measure G} [IsHaarMeasure ν] 
    [ν.IsInvInvariant] [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    {C q : ℝ} (t : Shrinks σ e C q) (law : smoothLaw e)
    (hν : IsAddHaarMeasure (ν.map e.exp.symm))

include t law hν
theorem Potential.shift_paid (R : Potential S T) {b : Ω → ℝ} (hb : PolyMoments μ b)
    (hd : 0 ≤ d) : Paid e ν σ μ d (fun g ω => b (R.P.shift g ω)) := by
  let y := asField hb.all
  have he : ⇑y =ᵐ[μ] b := asField_ae _
  have py : PolyMoments μ y := hb.congr he.symm
  refine ⟨_,shifted_cont σ R.strong y,fun n g => ?_,?_⟩
  · exact (R.P.apply _ _).trans ((R.P.mp _).quasiMeasurePreserving.ae_eq_comp he)
  · exact (t.tested_single R.strong R.P law hν py).high.atHeight hd

omit t law hν [IsTopologicalGroup G] [IsInvInvariant ν] [FiniteDimensional ℝ L]
    [BorelSpace L] in
theorem Potential.product_paid (R : Potential S T) (l : Dual ℝ U)
    {b : Ω → ℝ} {y : Hilbert μ} (hy : PolyMoments μ y) (he : ⇑y =ᵐ[μ] b)
    {hc : ∀ n, Continuous (fun g =>
      product (normalised σ d (R.row l) n g) (shifted σ S y n g))}
    (h : High (e := e) (Square μ) (ν.map e.exp.symm) (paired ν _ hc)) :
    Paid e ν σ μ d (fun g ω => l (R.f g ω) * b (R.P.shift g ω)) := by
  let A (n : ℕ) (g : G) := product (sample σ (R.row l) n g) (shifted σ S y n g)
  have ha (n : ℕ) : Continuous (A n) := (((R.regular l).comp (σ.cont (n:ℤ))).product
    (shifted_regular σ R.P R.strong hy.all n)).continuous
  refine ⟨A,ha,fun n g => ?_,?_⟩
  · exact (product_ae ((R.regular l).all _) (R.P.all _ hy.all)).trans ((R.row_ae l _).mul
      ((R.P.apply _ _).trans ((R.P.mp _).quasiMeasurePreserving.ae_eq_comp he)))
  · have eq := paired_smul (ν := ν) (e := e) ha (fun n => ((2^n:ℝ)^d)⁻¹)
    have E : paired (e := e) ν _ hc = atHeight d (paired ν A ha) := by
      refine Eq.trans ?_ eq
      apply paired_congr (hF := hc) (U := fun n g => ((2^n:ℝ)^d)⁻¹ • A n g)
        (hU := fun n => (ha n).const_smul (((2^n:ℝ)^d)⁻¹))
      intro n g
      dsimp only [normalised,A]
      rw [product_comm]
      exact (product_smul (R.P.all _ hy.all) ((R.regular l).all _) _).trans
        (congrArg (_ • ·) (product_comm _ _))
    rwa [← E]

end QINilpotent.PaperI.Powers
