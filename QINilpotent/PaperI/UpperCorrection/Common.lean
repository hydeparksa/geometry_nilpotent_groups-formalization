module

public import QINilpotent.PaperI.UpperCorrection.Base

/-! On the clock the unmarked second increment equals the second potential, and its passive rows vanish. -/
@[expose] public section
namespace QINilpotent.PaperI.Upper
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Ordered
open scoped RealInnerProductSpace
open Loops

variable {ι : Type} [Fintype ι] [DecidableEq ι] {U : Type*} [AddCommGroup U] [Module ℝ U]
    {T : Triple U ℝ} {A : Diagonal T ι}
    {Ω G L : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {Y : L} {S : Action G (Hilbert μ)}
    {R : Potential S T} {B : Coefficients Ω U} {β : ι → Hilbert μ} {s : ℝ}
    [IsProbabilityMeasure μ] [IsTopologicalGroup G] [FiniteDimensional ℝ U]
variable (h : Equations R e Y B) (hy : B.i ∈ T.common)
    (zero : ∀ x ∈ T.first, ∀ g, R.k x g =ᵐ[μ] 0)
include hy h

theorem common_mark (x : U) (t : ℝ) :
    K₀ h x t = (R.second x).field (e.exp (t • Y)) := by
  rw [second_total h x]
  have z : (T.T x).flip B.i = 0 := LinearMap.ext fun _ => T.mem_common.mp hy _ _
  have h0 (g : G) : R.row 0 g = 0 := by
    apply Lp.ext
    refine (R.row_ae 0 g).trans ?_
    exact (Lp.coeFn_zero _ _ _).symm
  simp only [z,Areas.based,Areas.total,Areas.along,h0,intervalIntegral.integral_zero,add_zero]

include zero in
theorem active_sum (A : Diagonal T ι) (g : G) (t : ℝ) :
    changeBase e S Y (E A.coordinates h) g t =
      (endpoint_varies R g).field (g * e.exp (t • Y)) +
      ∑ j, product (R.row (A.x j) g) (S.T g ((R.second (A.e j)).field (e.exp (t • Y)))) := by
  have hz (j : ι) : (R.second (A.s j)).field (e.exp (t • Y)) = 0 :=
    Lp.ext (((R.second (A.s j)).ae _).trans ((zero _ (A.s_mem j) _).trans
      (Lp.coeFn_zero _ _ _).symm))
  have hz' (j : ι) : product (R.row (A.p j) g) 0 = 0 := by
    have H := (R.regular (A.p j)).all g
    simpa only [zero_smul] using product_smul H H 0
  rw [einc,Fintype.sum_sum_type]
  simp only [Diagonal.coordinates,Sum.elim_inl,Sum.elim_inr,common_mark h hy,hz,map_zero,
    hz',Finset.sum_const_zero,add_zero]

end QINilpotent.PaperI.Upper
