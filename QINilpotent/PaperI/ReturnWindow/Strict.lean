module

public import QINilpotent.PaperI.ReturnWindow.Average

/-! A strict physical power gives a square window on the same line at any strictly greater height. No list or centring condition is required. -/
@[expose] public section
namespace QINilpotent.PaperI.Returns
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Measure Estimates Transfer
open PaperII (Dilations Stratified OrthogonalAction)
open PaperII.OrthogonalAction (diff)
open Areas (Bound BoxCost sample sample_cont paired shifted shifted_cont atHeight atHeight_apply)
open scoped CompactlySupported

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {x : Hilbert μ} {u : ℕ → Hilbert μ} {s a b T : ℝ} (U : Areas.Flow μ)

variable [IsProbabilityMeasure μ]

theorem Paid.strict (h : Paid .single b u) (hs : b < s) : Paid .square s u := by
  have t := summable_geometric_of_lt_one (show 0 ≤ (2 : ℝ)^(b-s) by positivity)
    (contraction (sub_neg.mpr hs))
  have g : BoundedSeq μ (fun n => ⇑(lower b u n)) := h
  refine (Square.of_decay t (fun _ => by positivity) g).congr fun n => ?_
  have eq : lower s u n = ((2 : ℝ)^(b-s))^n • lower b u n := by
    rw [lower,lower,smul_smul,← length_pow,Real.rpow_sub (by positivity),div_eq_mul_inv,
      mul_comm ((2^n : ℝ)^b),mul_assoc,mul_inv_cancel₀ (by positivity),mul_one]
  rw [eq]
  exact (Lp.coeFn_smul (((2 : ℝ)^(b-s))^n) (lower b u n)).symm

theorem interval_bound {K : ℝ≥0∞ → ℝ} (hT : 0 < T)
    (b : ∀ t ∈ Icc (0:ℝ) T, Bound K (U.primitive t x)) :
    Bound K (intervalPotential U x T) := by
  have h := Bound.average hT ((primitive_cont U x).intervalIntegrable _ _) b
  rw [sub_zero] at h
  simpa only [intervalPotential,bulk,Areas.total,neg_smul,one_smul,abs_neg,abs_one,one_mul]
    using h.smul (-1)

variable {G L : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)} {X : L}

theorem strict_window (P : Spatial S) (hS : S.Strong) (hx : PolyMoments μ x)
    (ha : 0 ≤ a) (hs : a*b < s) (h : (Areas.Flow.line e P hS X).Fresh b x) :
    ∃ p q : ℕ → Hilbert μ, Areas.ReturnWindow e S X a s x p q := by
  let U := Areas.Flow.line e P hS X
  let t (n : ℕ) := (2^n:ℝ)^a
  let z (n : ℕ) := U.primitive (t n) x
  let p (n : ℕ) := intervalPotential U x (t n)
  obtain ⟨K,hK,hb⟩ := h
  have hc (n : ℕ) (u : ℝ) (hu : u ∈ Icc (0:ℝ) (t n)) :
      Bound (fun r => K r * (2^n:ℝ)^(a*b)) (U.primitive u x) := by
    have d := hb (t n) (Real.one_le_rpow (one_le_pow₀ (by norm_num)) ha) u hu
    simpa only [t,← Real.rpow_mul (by positivity : 0 ≤ (2^n:ℝ))] using! d
  have ht (n : ℕ) : 0 < t n := by unfold t; positivity
  have hp := Paid.of_bounds (u := p) hK fun n => interval_bound U (ht n) (hc n)
  have hz := Paid.of_bounds (u := z) hK fun n => hc n _ ⟨(ht n).le,le_rfl⟩
  refine ⟨p,fun n => x - lower a z n,hx,fun n => interval_derivative U x (ht n),
    (hp.strict hs).square,?_⟩
  simp only [sub_sub_cancel]
  have hq := (hz.strict hs).lowered a
  have e (n : ℕ) : (2^n : ℝ)^(a-s) = ((2^n : ℝ)^(s-a))⁻¹ := by
    rw [← Real.rpow_neg (by positivity),neg_sub]
  simp_rw [e]
  exact hq.square

end QINilpotent.PaperI.Returns
