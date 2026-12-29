module

public import QINilpotent.PaperI.TraceTime.Unmarked

/-! The reader and spatial squares, together with a single time derivative, detect every measured row. -/
@[expose] public section
namespace QINilpotent.PaperI.Traces
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Loops

namespace Time
noncomputable def scale (a : ℝ) : Option Bool → ℝ
  | none => a
  | some false => 2
  | some true => 1
end Time

variable {U : Type*} [AddCommGroup U] [Module ℝ U]
    {T : Triple U ℝ} {B : Submodule ℝ U} {x y : U}
    {X Y : Submodule ℝ (Dual ℝ U)} {C : Submodule ℝ (U →ₗ[ℝ] Dual ℝ U)}
variable {Ω G L : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {Z Z' : L} {S : Action G (Hilbert μ)}
    {R : Powers.Potential S T} {A A' : Coefficients Ω U}
    {σ : DyadicLaw G} {a b d u v s t : ℝ} {l k : Dual ℝ U}
namespace Time

variable {ι : Type*} [Fintype ι] {f : Flag.Frame T ι}
    {r h : ℝ} [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {n : ℕ} (H : Stratified e δ i n)
    (V₀ : Basis (Option Bool) ℝ V)
    {p : Option Bool → U} {y₀ : Option Bool → Dual ℝ U}
    {g : Dual ℝ U → G → Hilbert μ} {k₀ : U → G → ℝ≥0∞ → ℝ}
    (tr : Trial S e (fun j => i (V₀ j)) p y₀ T g k₀)
    (b₀ : Letters σ e (fun j => i (V₀ j)) (scale a))
    (hf : Boxes μ σ 1 tr.R.f) (m : Measured σ tr.R (Coordinates.frame f) (fee f 1))
    (j : ι) (zero : p (some false) = 0)
    (time : RayPower e (fun z p => size p ((tr.R.second (f.e j)).field z))
      (i (V₀ (some false))) (u/2))
    (spatial : RayPower e (fun z p' => size p' (tr.R.row ((T.T (f.e j)).flip (p (some true))) z))
      (i (V₀ (some true))) h)
    (raw : ∀ l, RayPower e (fun z p => size p (tr.R.row l z)) (i (V₀ none)) 1)
variable [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν] [SFinite ν] [ν.IsInvInvariant] [ν.IsMulRightInvariant]
    [MeasurableSpace L] [BorelSpace L] (hν : IsAddHaarMeasure (ν.map e.exp.symm))

include H b₀ hf m zero time spatial raw hν

omit [IsInvInvariant ν] in
set_option maxHeartbeats 600000 in
theorem read (ha : 3/4 ≤ a) (hs : a < 1) (hr : a < r)
    (hu : 3/2 ≤ u) (hud : u < a+r) (hh : 1+h < a+r) :
    High (Square μ) (ν.map e.exp.symm)
      (observe ν σ e r (tr.R.first.map ((T.T (f.e j)).flip (p none)))) := by
  have I : Letter e σ S (i (V₀ none)) a := b₀.letter tr.R.strong tr.R.P none
  have hy : 3/2 < a+r := hu.trans_lt hud
  have ht : High (Square μ) (ν.map e.exp.symm)
      (observe ν σ e (a+r) (tr.R.second (f.e j))) := by
    apply High.of_powers H (squareCosts μ) V₀
    rintro (_|(_|_))
    · refine ⟨2,?_⟩
      rw [pow_two,mul_apply_eq_comp]
      exact second_square I (tr.equations none) _ ν _ (stratifiedLaw H)
        m hf zero_le_one (by linarith) (by linarith) hy (ordinary_pair f _)
        (raw _) (by linarith)
    · have J : Letter e σ S (i (V₀ (some false))) 2 := b₀.letter tr.R.strong tr.R.P _
      refine ⟨1,?_⟩
      rw [pow_one]
      exact based_high m J (tr.equations _) ((tr.marks _).trans zero) time
        ν _ (stratifiedLaw H) hu hud
    have J : Letter e σ S (i (V₀ (some true))) 1 := b₀.letter tr.R.strong tr.R.P _
    refine ⟨2,?_⟩
    rw [pow_two,mul_apply_eq_comp]
    refine second_square J (tr.equations _) _ ν _ (stratifiedLaw H)
      m hf zero_le_one zero_lt_one (by norm_num) hy (ordinary_pair f _)
      (w := h) ?_ (by linarith)
    rw [tr.marks]
    exact spatial
  have he := second_above I (tr.equations none) (f.e j) m hf zero_le_one (by linarith)
    ν (ν.map e.exp.symm) (stratifiedLaw H) (by linarith : a < a+r)
    (fun l k h => (ordinary_pair f _ l k h).trans_lt hy)
  rw [tr.marks,add_sub_cancel_left] at he
  simpa only [sub_sub_cancel] using (ht.derivative (squareCosts μ) H (i (V₀ none))).sub
    (squareCosts μ) he

end Time

end QINilpotent.PaperI.Traces
