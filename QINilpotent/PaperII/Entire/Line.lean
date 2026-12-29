module

public import QINilpotent.PaperII.Entire.Sheet
public import QINilpotent.PaperII.RowLeaves.Close

/-! Each good plane gives a linear parameter on a line.
Continuity extends this assertion to every base point.
Comparison by dilations then gives the same increment everywhere. -/
@[expose] public section
namespace QINilpotent.PaperII.EntirePlane
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial
open QINilpotent.PaperII.Fibres Graph PlaneCR Complex
open scoped RealInnerProductSpace InnerProduct
open Plane
open Phase

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [FiniteDimensional ℝ L]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [FiniteDimensional ℝ V]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [SecondCountableTopology G] {B : G ≃ G} {k l : ℝ≥0}
    {J : V →L[ℝ] V} {T : ℂ →L[ℝ] V} {x y : G} {u : G → V}
    {v : V} {S : Set V}

def Straight (e : ExpChart G L) (i : V →ₗ[ℝ] L) (u : G → V) (v : V) : Prop :=
  ∀ (x : G) (t : ℝ), u (x * e.exp (t • i v)) - u x =
    t • (u (x * e.exp (i v)) - u x)

theorem Rotates.straight (h : Rotates H μ B T J) (p : Flat e i T) (r : Function.Injective T)
    (j : ∀ v, J (J v) = -v) (a : LipschitzWith k B) (b : LipschitzWith l B.symm) :
    Straight e i (H.horizontal.p ∘ B) (T 1) := by
  let u := H.horizontal.p ∘ B
  have c : Continuous u := H.horizontal.cont.comp a.continuous
  intro x t
  suffices z : (fun y => u (y * e.exp (t • i (T 1))) - u y) =
      fun y => t • (u (y * e.exp (i (T 1))) - u y) from congrFun z x
  apply (Continuous.ae_eq_iff_eq μ (by fun_prop) (by fun_prop)).mp
  filter_upwards [h.sheets p a] with y d
  obtain ⟨_,m⟩ := p.lip H y
  obtain ⟨_,n⟩ := inverse H b r y
  let w (z) := u (sheet e i T y z)
  have f : Continuous w := c.comp m.continuous
  have v (z q) : w (z+q) - w z = w q - w 0 := plane H (a.comp m) n j d z q
  have z : w 0 = u y := by simp [w,sheet,e.zero]
  have C : Continuous (fun t : ℝ => w (t • (1:ℂ)) - w 0) := by fun_prop
  have A (s t : ℝ) : w ((s+t) • (1:ℂ)) - w 0 =
      (w (s • (1:ℂ)) - w 0) + (w (t • (1:ℂ)) - w 0) := by
    rw [add_smul,← v (s • (1:ℂ)) (t • (1:ℂ))]
    abel
  have g := real_parameter C A t
  rw [z,one_smul] at g
  simpa only [w,sheet,map_smul] using g

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [FiniteDimensional ℝ L]
    [FiniteDimensional ℝ V] [IsIsometricSMul G G] in
theorem Straight.compare (d : Straight e i u v) (H : Stratified e D i c)
    (a : LipschitzWith k u) (x y : G) :
    u (x * e.exp (i v)) - u x = u (y * e.exp (i v)) - u y := by
  let z (r : ℝ) := e.exp (r⁻¹ • i v)
  have b : ∀ᶠ r in 𝓝[>] (0:ℝ), D.δ r (z r) ∈ closedBall 1 (dist (e.exp (i v)) 1) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [show z r = e.exp (i (r⁻¹ • v)) by rw [map_smul],H.scale hr,
      smul_inv_smul₀ (ne_of_gt hr)]
    exact mem_closedBall.mpr le_rfl
  have w (x) : ∀ᶠ r in 𝓝[>] (0:ℝ), r • (u (x * z r) - u x) = u (x * e.exp (i v)) - u x := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [show z r = e.exp (r⁻¹ • i v) from rfl,d x,smul_inv_smul₀ (ne_of_gt hr)]
  exact tendsto_nhds_unique (RowLeaves.transfer D b x y a (w x))
    (tendsto_const_nhds.congr' ((w y).mono fun _ e => e.symm))

end QINilpotent.PaperII.EntirePlane
