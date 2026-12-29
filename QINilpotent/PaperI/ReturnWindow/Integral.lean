module

public import QINilpotent.PaperI.ReturnWindow.Fields
public import QINilpotent.PaperI.LengthCost.Ray

/-! Integration along a signed segment. A velocity splits into an endpoint difference and the integral of a smaller residual. -/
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

variable {G L V ι : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {σ : DyadicLaw G} {w : ι → L} {a : ι → ℝ}
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ}
    {φ ψ : Kernel e} {m : ℕ}
variable
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Action G (Hilbert μ)} {x y : Hilbert μ} {f : G → Hilbert μ}
    {s : ℝ} {α : ι → Hilbert μ}
variable {v : L} {t : ℝ} {u : ℕ → Hilbert μ}
variable {K : ℝ≥0∞ → ℝ} {a₀ : ℝ} {z : Hilbert μ} {p q : ℕ → Hilbert μ}
    {U : Areas.Flow μ} {I : Areas.Letter e σ S v a₀}

theorem segment_signed [IsFiniteMeasure μ] {F : ℝ → Hilbert μ}
    (hi : IntervalIntegrable F volume 0 t)
    (h : ∀ s, |s| ≤ |t| → Bound K (F s)) :
    Bound (fun p => |t| * K p) (∫ s in (0:ℝ)..t, F s) := by
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht]
    exact Bound.segment ht hi fun s hs => h s (by
      rw [abs_of_nonneg ht,abs_of_nonneg hs.1]; exact hs.2)
  · rw [intervalIntegral.integral_symm,abs_of_nonpos ht]
    have b := Bound.integral ht hi.symm fun s hs => h s (by
      rw [abs_of_nonpos ht,abs_of_nonpos hs.2]; exact neg_le_neg hs.1)
    simpa only [zero_sub,neg_one_smul,abs_neg,abs_one,one_mul] using b.smul (-1)

theorem primitive_signed [IsFiniteMeasure μ] (U : Areas.Flow μ) (t : ℝ) (h : Bound K x) :
    Bound (fun p => |t| * K p) (U.primitive t x) :=
  segment_signed ((U.continuous x).intervalIntegrable _ _) fun s _ => U.bound s h

theorem primitive_difference (I : Areas.Letter e σ S v a₀)
    (h : Generator S e v x y) (t : ℝ) :
    I.flow.primitive t y = I.flow.T t x - x := by
  have b := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun s _ => h.line s) ((I.flow.continuous y).intervalIntegrable _ _)
  simpa only [zero_smul,e.zero,S.one] using! b

theorem flow_value (I : Areas.Letter e σ S v a₀)
    (add : ∀ g h, f (g*h) = f g + S.T g (f h)) (vel : Areas.Velocity e S v f x) (t : ℝ) :
    f (e.exp (t • v)) = I.flow.primitive t x := by
  simpa only [one_mul,Areas.incoming,cocycle_one add,S.one,zero_add] using I.increment vel 1 t

theorem window_segment [IsFiniteMeasure μ] (I : Areas.Letter e σ S v a₀)
    (g : ∀ n, Generator S e v (p n) (x - q n))
    (h : Paid .single s p) (r : Paid .single (s-a₀) q) :
    ∃ K : ℝ≥0∞ → ℝ, Allowance K ∧ ∀ n : ℕ, ∀ t : ℝ, |t| ≤ (2^n : ℝ)^a₀ →
      Bound (fun u => K u * (2^n : ℝ)^s) (I.flow.primitive t x) := by
  obtain ⟨A,hA,b⟩ := h.bounds
  obtain ⟨B,hB,c⟩ := r.bounds
  refine ⟨_,(hA.add hA).add hB,fun n t ht => ?_⟩
  have e := primitive_difference I (g n) t
  rw [I.flow.primitive_sub] at e
  rw [eq_add_of_sub_eq e]
  have z := primitive_signed I.flow t (c n)
  refine (((I.flow.bound t (b n)).sub (b n)).add z).mono fun u => ?_
  rw [add_mul,add_mul]
  refine add_le_add le_rfl ?_
  calc |t| * (B u * (2^n : ℝ)^(s-a₀))
      ≤ (2^n : ℝ)^a₀ * (B u * (2^n : ℝ)^(s-a₀)) :=
        mul_le_mul_of_nonneg_right ht (mul_nonneg (hB.nonneg _) (by positivity))
    _ = _ := by
      rw [mul_left_comm,← Real.rpow_add (by positivity),add_sub_cancel]

end QINilpotent.PaperI.Returns
