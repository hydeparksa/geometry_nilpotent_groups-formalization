module

public import QINilpotent.PaperI.TraceHeat.Equation

/-! Mixed readings against a spanning list determine the whole mixed row space. Once the potential is paid, all these readings are paid as well. -/
@[expose] public section
namespace QINilpotent.PaperI.Traces
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Loops
variable {U : Type*} [AddCommGroup U] [Module ℝ U]
    {T : Triple U ℝ} {B : Submodule ℝ U} {x y : U}
    {X Y : Submodule ℝ (Dual ℝ U)} {C : Submodule ℝ (U →ₗ[ℝ] Dual ℝ U)}
variable {Ω G L : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {Z Z' : L} {S : Action G (Hilbert μ)}
    {R : Powers.Potential S T} {A A' : Coefficients Ω U}
    {σ : DyadicLaw G} {a b d u v s t : ℝ} {l k : Dual ℝ U}
variable {κ : Type*} [Fintype κ] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν] [MeasurableSpace L]
    {w : Option κ → L} {m : κ → U}


omit [Fintype κ] in
theorem mixed_span (span : B ≤ Submodule.span ℝ (range m))
    (h : ∀ j k, (T.T (m j)).flip (m k) ∈ X) :
    mixed T B ≤ X := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,y,hy,rfl⟩
  let A : U →ₗ[ℝ] Dual ℝ U := {
    toFun z := (T.T z).flip y
    map_add' a b := by ext; simp
    map_smul' t a := by ext; simp }
  have hh (j) : (T.T (m j)).flip y ∈ X := by
    change y ∈ X.comap (T.T (m j)).flip
    refine Submodule.span_le.mpr ?_ (span hy)
    rintro _ ⟨k,rfl⟩
    exact h j k
  change x ∈ X.comap A
  refine Submodule.span_le.mpr ?_ (span hx)
  rintro _ ⟨j,rfl⟩
  exact hh j

variable [FiniteDimensional ℝ L] [BorelSpace L] [IsAddHaarMeasure (ν.map e.exp.symm)]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {n : ℕ} (H : Stratified e δ i n)
    (h : Equation (stratifiedLaw H) ν σ w R m l s)

include h
omit [Fintype κ] in
theorem Equation.gains (span : B ≤ Submodule.span ℝ (range m))
    (hp : High (Square μ) (ν.map e.exp.symm) (observe ν σ e (2+s) R.third)) :
    Gains e ν σ R B l s := by
  refine ⟨hp,?_,?_⟩
  · let X := (highSpace e μ (ν.map e.exp.symm) (squareCosts μ)).comap
      ((heightMap e μ s).comp (R.source e ν σ))
    suffices hx : mixed T B ≤ X from fun _ hl => hx hl
    apply mixed_span span
    intro j k
    change High (Square μ) (ν.map e.exp.symm)
      (observe ν σ e s (R.first.map ((T.T (m j)).flip (m k))))
    have hh := (hp.derivative (squareCosts μ) H (w (some j))).derivative (squareCosts μ) H (w (some k))
    simpa only [add_sub_cancel_left] using (h.spatial j k).sub (squareCosts μ) hh
  simpa only [sub_sub_cancel] using (hp.derivative (squareCosts μ) H (w none)).sub
    (squareCosts μ) h.temporal

end QINilpotent.PaperI.Traces
