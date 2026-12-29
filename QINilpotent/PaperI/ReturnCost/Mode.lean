module

public import QINilpotent.PaperI.ReturnTest.Generator
public import QINilpotent.PaperI.AreaSquare.Recurrence
public import QINilpotent.PaperI.AreaSquare.Tests

/-! Single scale and square estimates at a common height. The two forms use the same window and residual. -/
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

inductive Mode where
  | single
  | square

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B C : ℕ → Ω → ℝ} {K : ℝ≥0∞ → ℝ} {x y : Hilbert μ}
    {u v : ℕ → Hilbert μ} {s a b q : ℝ} {d : Mode}

def Mode.space : Mode → (μ : Measure Ω) → (ℕ → Ω → ℝ) → Prop
  | .single => BoundedSeq
  | .square => Square

theorem Mode.bounded (h : d.space μ B) : BoundedSeq μ B := by
  cases d
  · exact h
  · exact Square.bounded h

theorem Mode.scale (h : d.space μ B) (r : ℝ) : d.space μ (fun n ω => r * B n ω) := by
  cases d
  · exact BoundedSeq.scale h r
  · exact Square.scale h r

theorem Mode.congr (h : d.space μ B) (e : ∀ n, B n =ᵐ[μ] C n) : d.space μ C := by
  cases d
  · exact BoundedSeq.congr h e
  · exact Square.congr h e

theorem Mode.dominated (h : d.space μ B) (m : ∀ n, AEStronglyMeasurable (C n) μ)
    (e : ∀ n, ∀ᵐ ω ∂μ, |C n ω| ≤ |B n ω|) : d.space μ C := by
  cases d
  · exact BoundedSeq.of_le h m e
  · exact Square.of_le h m e

theorem Mode.geometric [IsProbabilityMeasure μ] (h : d.space μ B) (hq : 0 ≤ q) (hl : q < 1) :
    d.space μ (fun n ω => ∑' k : ℕ, q^k * |B (n+k) ω|) := by
  cases d
  · exact BoundedSeq.geometric h hq hl
  · exact Square.geometric h hq hl

noncomputable def lower (s : ℝ) (u : ℕ → Hilbert μ) (n : ℕ) :=
  ((2^n : ℝ)^s)⁻¹ • u n

def Paid (d : Mode) (s : ℝ) (u : ℕ → Hilbert μ) := d.space μ (fun n => ⇑(lower s u n))

theorem lower_zero (u : ℕ → Hilbert μ) : lower 0 u = u := by
  funext n
  simp [lower]

theorem lower_back (s : ℝ) (u : ℕ → Hilbert μ) (n : ℕ) :
    (2^n : ℝ)^s • lower s u n = u n :=
  smul_inv_smul₀ (by positivity) _

namespace Paid

theorem bounded (h : Paid d s u) : Paid .single s u := Mode.bounded h

theorem scale (h : Paid d s u) (r : ℝ) : Paid d s (fun n => r • u n) := by
  refine Mode.congr (Mode.scale h r) fun n => ?_
  simpa only [lower,smul_comm r] using! (Lp.coeFn_smul r (lower s u n)).symm

theorem bounds (h : Paid d s u) :
    ∃ K : ℝ≥0∞ → ℝ, Allowance K ∧ ∀ n, Bound (fun p => K p * (2^n : ℝ)^s) (u n) := by
  have a : BoundedSeq μ (fun n => ⇑(lower s u n)) := h.bounded
  obtain ⟨K,hK,b⟩ := a.bound
  refine ⟨K,hK,fun n => ?_⟩
  have c : Bound K (lower s u n) := ⟨a.all n,b n⟩
  have e := c.scale (show 0 ≤ (2^n : ℝ)^s by positivity)
  rw [lower_back] at e
  exact e.mono fun _ => (mul_comm _ _).le

theorem poly (h : Paid d s u) (n : ℕ) : PolyMoments μ (u n) := by
  obtain ⟨K,hK,b⟩ := h.bounds
  apply (b n).poly
  simpa only [mul_comm _ ((2^n : ℝ)^s)] using
    hK.scale (show 0 ≤ (2^n : ℝ)^s by positivity)

theorem of_bounds (hK : Allowance K)
    (h : ∀ n, Bound (fun p => K p * (2^n : ℝ)^s) (u n)) : Paid .single s u := by
  have e (n : ℕ) : Bound K (lower s u n) := by
    refine ((h n).scale (show 0 ≤ ((2^n : ℝ)^s)⁻¹ by positivity)).mono fun p => ?_
    rw [mul_comm (K p), inv_mul_cancel_left₀ (by positivity)]
  exact (show BoundedSeq μ (fun n => ⇑(lower s u n)) from
    ⟨fun n => (e n).all,K,hK,fun n => (e n).le⟩)

theorem square (h : Paid .square s u) : Areas.Squares (lower s u) := h

end Paid

end QINilpotent.PaperI.Returns
