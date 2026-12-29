module

public import QINilpotent.PaperI.ListSquare.Envelope

/-! Norm estimates on finite sets of scales. We treat both square functions and single scales. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates.Uniform
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

open Scaling

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : ℕ → Ω → ℝ} {D E : ℝ≥0∞ → ℝ} {q : Bool}

/-- For the bounded version the only windows needed are singletons. -/
def Window (q : Bool) (s : Finset ℕ) : Prop := q = true ∨ ∃ n, s = {n}

/-- Polynomial dependence on the moment exponent will be imposed on the same bound
for every kernel in the test class. -/
structure Control (μ : Measure Ω) (q : Bool) (D : ℝ≥0∞ → ℝ) (X : ℕ → Ω → ℝ) : Prop where
  all : ∀ n, HasMoments μ (X n)
  bound : ∀ s, Window q s → ∀ p : ℝ≥0∞, 2 ≤ p → p ≠ ∞ → lpNorm (squareNorm s X) p μ ≤ D p

theorem Control.row (a : Control μ q D X) (n : ℕ) (p : ℝ≥0∞) (hp : 2 ≤ p) (ht : p ≠ ∞) :
    lpNorm (X n) p μ ≤ D p := by
  have v := a.bound {n} (.inr ⟨n,rfl⟩) p hp ht
  unfold squareNorm at v
  simp only [Finset.sum_singleton, Real.sqrt_sq_eq_abs] at v
  exact (lpNorm_norm (a.all n).meas p).ge.trans v

theorem Control.bounded (a : Control μ q D X) (h : Allowance D) : BoundedSeq μ X :=
  ⟨a.all,_,h,a.row⟩

theorem Control.weaken (a : Control μ q D X) (h : ∀ p, D p ≤ E p) : Control μ q E X :=
  ⟨a.all,fun s w p hp ht => (a.bound s w p hp ht).trans (h p)⟩

theorem Control.abs (a : Control μ q D X) : Control μ q D (fun n o => |X n o|) := by
  refine ⟨fun n p ht => (a.all n p ht).norm,fun s w p hp ht => ?_⟩
  have v := a.bound s w p hp ht
  unfold squareNorm at v ⊢
  simpa only [sq_abs] using v

theorem Control.scale (a : Control μ q D X) {c : ℝ} (hc : 0 ≤ c) :
    Control μ q (fun p => c * D p) (fun n o => c * X n o) := by
  refine ⟨fun n p ht => (a.all n p ht).const_smul c,fun s w p hp ht => ?_⟩
  have e : squareNorm s (fun n o => c * X n o) = fun o => c • squareNorm s X o := by
    funext o
    simp only [squareNorm,mul_pow,← Finset.mul_sum,Real.sqrt_mul (sq_nonneg c),
      Real.sqrt_sq hc,smul_eq_mul]
  rw [e,lp_scalar,abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left (a.bound s w p hp ht) hc

omit [MeasurableSpace Ω] in
theorem square_add (X Y : ℕ → Ω → ℝ) (s : Finset ℕ) (o : Ω) :
    squareNorm s (fun n t => X n t + Y n t) o ≤ squareNorm s X o + squareNorm s Y o := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),?_⟩
  unfold squareNorm
  simp only [add_sq,Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact add_le_add_left (add_le_add_right
    (mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt s (fun i => X i o)
      (fun i => Y i o)) zero_le_two) _) _

variable [IsProbabilityMeasure μ]

theorem Control.square (a : Control μ true D X) (h : Allowance D) : Square μ X :=
  Square.of_norm h a.all (fun n => a.bound (Finset.range n) (.inl rfl))

theorem Control.dominate (a : Control μ q D X)
    (m : ∀ n, AEStronglyMeasurable (Y n) μ) (e : ∀ n, ∀ᵐ o ∂μ, |Y n o| ≤ |X n o|) :
    Control μ q D Y := by
  have all (n) : HasMoments μ (Y n) := fun p ht => (a.all n p ht).mono (m n) (e n)
  refine ⟨all,fun s w p hp ht => le_trans ?_ (a.bound s w p hp ht)⟩
  apply lp_le_ae (squareNorm_moments all s).meas (squareNorm_moments a.all s p ht)
  filter_upwards [ae_all_iff.mpr e] with o r
  simp only [squareNorm,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun n _ => sq_le_sq.mpr (r n))

theorem Control.add (a : Control μ q D X) (b : Control μ q E Y) :
    Control μ q (fun p => D p + E p) (fun n o => X n o + Y n o) := by
  have all (n) := (a.all n).add (b.all n)
  refine ⟨all,fun s w p hp ht => ?_⟩
  have m := squareNorm_moments a.all s p ht
  have r := squareNorm_moments b.all s p ht
  refine le_trans (lp_le_ae (squareNorm_moments all s).meas (m.add r) ?_)
    ((lpNorm_add_le m (one_le_two.trans hp)).trans
      (add_le_add (a.bound s w p hp ht) (b.bound s w p hp ht)))
  refine Eventually.of_forall fun o => ?_
  rw [squareNorm,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (square_add X Y s o).trans (le_abs_self _)

theorem Control.sum {ι : Type*} (s : Finset ι) {U : ι → ℕ → Ω → ℝ}
    {C : ι → ℝ≥0∞ → ℝ} (h : ∀ i, Control μ q (C i) (U i)) :
    Control μ q (fun p => ∑ i ∈ s, C i p) (fun n o => ∑ i ∈ s, U i n o) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ _ _ => by simp,?_⟩
    unfold squareNorm
    simp
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

end QINilpotent.PaperI.Estimates.Uniform
