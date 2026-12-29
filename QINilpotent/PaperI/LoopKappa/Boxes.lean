module

public import QINilpotent.PaperI.LoopKappa.Time
public import QINilpotent.PaperI.LoopKappa.Second
public import QINilpotent.PaperI.LoopKappa.Spatial

/-! The two-arm list has measured cost equal to the half weights, and the full cost is the larger raw travel exponent. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ} [Fintype ι]
variable {Ω G L : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {X Y : L} {S : Action G (Hilbert μ)}
    {R : Potential S T} {A B : Coefficients Ω U}
variable [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]

namespace Kappa
variable {σ : DyadicLaw G} {w h a u : ℝ} {f : Flag.Frame T ι} {i : ι}
    (z : Range f i h w a u)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    {j : V →ₗ[ℝ] L} {δ : Dilations G} {n : ℕ} (H : Stratified e δ j n)
    (v : Basis Bool ℝ V)
    {x : Bool → U} {y : Bool → Dual ℝ U}
    {g : Dual ℝ U → G → Hilbert μ} {k : U → G → ℝ≥0∞ → ℝ}
    (tr : Trial S e (fun b => j (v b)) x y T g k)
    (hx : x true = f.e i) (hy : x false = 0)

noncomputable def weights (a : ℝ) (b : Bool) : ℝ := cond b a 1

variable (letters : Letters σ e (fun b => j (v b)) (weights a))
    (mt : ∀ l, RayPower e (fun x p => size p (g (reading f l) x)) (j (v false)) (half f l))
    (ms : ∀ l, RayPower e (fun x p => size p (g (reading f l) x)) (j (v true))
      ((f.w l:ℝ) / ((f.w i:ℝ)+1/2)))
    (rt : ∀ l, RayPower e (fun x p => size p (g l x)) (j (v false)) (1/2))
    (rs : ∀ l, RayPower e (fun x p => size p (g l x)) (j (v true)) 1)

include H letters
omit [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]

include z mt ms in
theorem measured : Measured σ tr.R (Coordinates.frame f) (half f) := by
  intro l
  refine tr.toSystem.row_box H v letters _ ?_
  rintro (_|_)
  · exact ⟨half f l,(one_mul _).le,mt l⟩
  refine ⟨_,?_,ms l⟩
  change a * _ ≤ _
  have hn : 0 ≤ (f.w l:ℝ) := Rat.cast_nonneg.mpr (by linarith [(f.bounds l).1])
  have hi : 0 ≤ (f.w i:ℝ) := Rat.cast_nonneg.mpr (by linarith [(f.bounds i).1])
  rw [← mul_div_assoc,div_le_iff₀ (by linarith : 0 < (f.w i:ℝ)+1/2)]
  unfold half
  nlinarith [mul_le_mul_of_nonneg_right z.fit hn]

include rt rs in
theorem full : Boxes μ σ (max (1/2) a) tr.R.f := by
  refine tr.toSystem.box H v letters ((by norm_num : (0:ℝ) ≤ 1/2).trans (le_max_left _ _)) ?_
  rintro l (_|_)
  · exact ⟨_,(one_mul _).le.trans (le_max_left _ _),rt l⟩
  exact ⟨_,(mul_one _).le.trans (le_max_right _ _),rs l⟩

end Kappa

end QINilpotent.PaperI.Loops
