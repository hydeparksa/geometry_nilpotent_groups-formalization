module

public import QINilpotent.PaperI.TraceFirst.Second

/-! The pure cubes of the potential control its ordered mixed derivative, and hence the other set of one-sided readings. -/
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
namespace First

variable {ι : Type*} [Fintype ι] {f : Flag.Frame T ι}
    {r h m : ℝ} (z : Scales a r h m)

variable [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {n : ℕ} (H : Stratified e δ i n)
    (V₀ : Basis (Option Bool) ℝ V)
    {p : Option Bool → U} {y₀ : Option Bool → Dual ℝ U}
    {g : Dual ℝ U → G → Hilbert μ} {k₀ : U → G → ℝ≥0∞ → ℝ}
    (tr : Trial S e (fun j => i (V₀ j)) p y₀ T g k₀)
    (b₀ : Letters σ e (fun j => i (V₀ j)) (scale a))
    (q : Counts σ tr.R f B a m) (le : radical T ≤ B)
    (inside : ∀ j, p (some j) ∈ B)
    (fresh : ∀ j, OnArm e tr.R (i (V₀ (some j))) 1 (Traces.mixed T B) h)
    (raw : ∀ l, RayPower e (fun z p => size p (tr.R.row l z)) (i (V₀ none)) 1)
variable [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν] [SFinite ν] [ν.IsInvInvariant] [ν.IsMulRightInvariant]
    [MeasurableSpace L] [BorelSpace L] (hν : IsAddHaarMeasure (ν.map e.exp.symm))

include z H b₀ q le inside fresh raw hν

set_option maxHeartbeats 600000 in
theorem third_read (j : Bool) :
    High (Square μ) (ν.map e.exp.symm)
      (observe ν σ e r (tr.R.first.map ((T.T (p none)).flip (p (some j))))) := by
  obtain ⟨_,_,t⟩ := b₀.shrinks H V₀
  obtain ⟨_,terms⟩ := tr.terms
  have I : Letter e σ S (i (V₀ none)) a := b₀.letter tr.R.strong tr.R.P none
  have hd : 3/2 < 1+(a+r)-a := by linarith [z.low,z.gap]
  have hh : High (Square μ) (ν.map e.exp.symm)
      (observe ν σ e (1+(a+r)) tr.R.third) := by
    apply High.of_powers H (squareCosts μ) V₀
    rintro (_|k)
    · exact ⟨3,cube_high q.measured t (stratifiedLaw H) hν q.full I (tr.equations none)
        (terms none) z.positive z.small.le z.height H
        (raw_ordered q.measured I z.positive hd _) (raw _) (by linarith [z.small,z.gap])⟩
    have J : Letter e σ S (i (V₀ (some k))) 1 := b₀.letter tr.R.strong tr.R.P (some k)
    have hi : (tr.B (some k)).i ∈ B := (tr.marks (some k)).symm ▸ inside k
    exact ⟨3,cube_high q.measured t (stratifiedLaw H) hν q.full J (tr.equations (some k))
      (terms (some k)) zero_lt_one le_rfl z.height H (ordered_spatial z q le hi J (fresh k))
      (fresh k _ (mixed_row T B hi hi)) (by linarith [z.cheap,z.gap])⟩
  have J : Letter e σ S (i (V₀ (some j))) 1 := b₀.letter tr.R.strong tr.R.P (some j)
  have he := mixed_high q.measured t (stratifiedLaw H) hν q.full I (tr.equations none)
    (terms none) z.positive z.small.le z.height H J (tr.equations (some j))
    zero_lt_one le_rfl (raw_ordered q.measured J zero_lt_one hd _)
  rw [tr.marks,tr.marks,show 1+(a+r)-a-1 = r by ring] at he
  have hk := (hh.derivative (squareCosts μ) H (i (V₀ none))).derivative
    (squareCosts μ) H (i (V₀ (some j)))
  simpa only [add_sub_cancel_left] using he.sub (squareCosts μ) hk

end First

end QINilpotent.PaperI.Traces
