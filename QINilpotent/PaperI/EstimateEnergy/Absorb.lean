module

public import QINilpotent.PaperI.ListSquare.Convolution

/-!
# Closing an estimate at a fixed forward shift

The auxiliary local seminorm may grow geometrically at a sample-dependent
cost. Iteration removes this cost before taking any moments. Only the
prescribed residual majorant needs to be measurable.
-/
@[expose] public section
namespace QINilpotent.PaperI.Estimates.Heat.Energy
open Scaling Filter Topology MeasureTheory

variable {t D c : ℝ} {j : ℕ}

/-- A local estimate on each of a finite chain of nested balls. The same
error `E` is paid at each step. -/
theorem nested {u : ℕ → ℝ} {k : ℕ} {E : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (hE : 0 ≤ E) (step : ∀ i < k, u i ≤ t * u (i+1) + E) :
    u 0 ≤ t^k * u k + 2 * E := by
  induction k generalizing u with
  | zero => simp only [pow_zero, one_mul]; linarith
  | succ k ih =>
    have h := ih (u := fun i => u (i+1)) (fun i hi => step (i+1) (by omega))
    apply (step 0 (Nat.succ_pos _)).trans
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_left h ht, mul_le_mul_of_nonneg_right ht' hE]

/-- Recover any prescribed decay `r⁻ˢ` from the loss `rᵃ` of the outer norm
by using `s+a` nested balls. The coefficient `L` on the known residual may
depend on `r`. -/
theorem nested_decay {u : ℕ → ℝ} {s a : ℕ} {C M N L r A B : ℝ}
    (hr : 0 < r) (hC : 0 ≤ C) (ht : C / r ≤ 1/2)
    (hE : 0 ≤ (N / r^s) * A + L * B)
    (outer : u (s+a) ≤ M * r^a * A)
    (step : ∀ i < s+a, u i ≤ C / r * u (i+1) + ((N / r^s) * A + L * B)) :
    u 0 ≤ (C^(s+a)*M + 2*N) / r^s * A + 2*L*B := by
  have pos := div_nonneg hC hr.le
  apply (nested pos ht hE step).trans
  apply (add_le_add_left (mul_le_mul_of_nonneg_left outer (pow_nonneg pos (s+a))) _).trans
  rw [div_pow, pow_add r]
  exact le_of_eq (by field_simp; ring)

/-- A geometric series controls a recurrence that pays for its error
at the current index and refers to the unknown at index `n+j`. -/
theorem forward_bound {u v : ℕ → ℝ} {M : ℝ} (hD : 1 ≤ D)
    (ht : 0 ≤ t) (small : t * D^j < 1)
    (growth : ∀ n, u n ≤ M * D^n)
    (step : ∀ n, u n ≤ t * u (n+j) + c * |v n|)
    (n : ℕ) (hs : Summable (fun k : ℕ => t^k * |v (n+k*j)|)) :
    u n ≤ c * ∑' k : ℕ, t^k * |v (n+k*j)| := by
  have bound (k : ℕ) :
      u n ≤ t^k * u (n+k*j) + c * ∑ i ∈ Finset.range k, t^i * |v (n+i*j)| := by
    induction k with
    | zero => simp
    | succ k ih =>
      apply ih.trans
      rw [Nat.succ_mul, ← Nat.add_assoc, Finset.sum_range_succ, pow_succ]
      have h := mul_le_mul_of_nonneg_left (step (n+k*j)) (pow_nonneg ht k)
      linarith
  have hD' : 0 ≤ D := zero_le_one.trans hD
  have limit := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (mul_nonneg ht (pow_nonneg hD' j)) small).const_mul (M * D^n)
  rw [mul_zero] at limit
  have sum := limit.add (hs.hasSum.tendsto_sum_nat.const_mul c)
  rw [zero_add] at sum
  apply ge_of_tendsto sum
  refine Eventually.of_forall fun k => (bound k).trans (add_le_add_left ?_ _)
  apply (mul_le_mul_of_nonneg_left (growth _) (pow_nonneg ht k)).trans
  rw [pow_add, mul_pow, ← pow_mul D j k, Nat.mul_comm j k]
  exact le_of_eq (by ring)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : ℕ → Ω → ℝ}

/-- Mixing the majorant along an arithmetic progression avoids extracting a
root of the contraction factor and also works for a shift of zero. -/
theorem stride (hB : Square μ B) (ht : 0 ≤ t) (hlt : t < 1) (j : ℕ) :
    Square μ (fun n ω => ∑' k : ℕ, t^k * |B (n+k*j) ω|) ∧
    ∀ᵐ ω ∂μ, ∀ n, Summable (fun k : ℕ => t^k * |B (n+k*j) ω|) := by
  obtain ⟨K,hK,b⟩ := hB.bounded.bound
  have sw := summable_geometric_of_lt_one ht hlt
  have series (n : ℕ) := weighted_series (B := fun k => B (n+k*j)) sw
    (pow_nonneg ht) hK (fun k => hB.all _) (fun k => b _)
  have summable := ae_all_iff.mpr (fun n => (series n).1)
  obtain ⟨U,hU,hs⟩ := hB.majorant
  refine ⟨⟨fun n => (series n).2.1,_,hU.scale (∑' k : ℕ, t^k),fun s => ?_⟩,summable⟩
  filter_upwards [ae_all_iff.mpr hs,summable] with ω hb hx
  refine infinite_mix (a := fun k n => B (n+k*j) ω) s (pow_nonneg ht) sw ?_ hx
  intro k
  have hi : Function.Injective (fun n : ℕ => n+k*j) := fun _ _ => Nat.add_right_cancel
  simpa only [Finset.sum_image hi.injOn] using hb (s.image (fun n => n+k*j))

/-- The resulting square majorant is uniform over all the tests defining
`A`. No measurability or moment assumption on `A` or its growth cost is used.
For residuals at index `n+j`, apply this with `hB.forward j`. -/
theorem square_absorb (hB : Square μ B) (hD : 1 ≤ D) (ht : 0 ≤ t)
    (small : t * D^j < 1)
    (growth : ∀ᵐ ω ∂μ, ∃ M : ℝ, ∀ n, A n ω ≤ M * D^n)
    (step : ∀ᵐ ω ∂μ, ∀ n, A n ω ≤ t * A (n+j) ω + c * |B n ω|) :
    ∃ F, Square μ F ∧ ∀ᵐ ω ∂μ, ∀ n, A n ω ≤ F n ω := by
  have hlt : t < 1 := (le_mul_of_one_le_right ht (one_le_pow₀ hD)).trans_lt small
  obtain ⟨sq,hs⟩ := stride hB ht hlt j
  refine ⟨_,sq.scale c,?_⟩
  filter_upwards [growth,step,hs] with ω hω hstep hsum
  obtain ⟨M,hm⟩ := hω
  exact fun n => forward_bound (u := fun k => A k ω) (v := fun k => B k ω)
    hD ht small hm hstep n (hsum n)

/-- After choosing the target decay `s`, the constants and the definition
of `A` may depend on `s`. Select one large scale with a sufficiently small
feedback coefficient. The deterministic factor `G` accounts for the change
of volume and the normalisation of the distribution. -/
theorem large_scale {q G C : ℝ} {L s : ℕ}
    (hB : Square μ B) (hD : 1 ≤ D) (hq : 1 < q) (hG : 0 ≤ G) (hC : 0 ≤ C)
    (decay : (G * D)^L < q^s)
    (growth : ∀ᵐ ω ∂μ, ∃ M : ℝ, ∀ n, A n ω ≤ M * D^n)
    (step : ∀ᶠ l : ℕ in atTop, ∃ K : ℝ, ∀ᵐ ω ∂μ, ∀ n,
      A n ω ≤ (C * G^(L*l) / (q^l)^s) * A (n+L*l) ω + K * |B (n+L*l) ω|) :
    ∃ F, Square μ F ∧ ∀ᵐ ω ∂μ, ∀ n, A n ω ≤ F n ω := by
  have hD' := zero_le_one.trans hD
  have hq' := zero_lt_one.trans hq
  have lt : (G * D)^L / q^s < 1 := (div_lt_one (by positivity)).mpr decay
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) lt).const_mul C
  rw [mul_zero] at lim
  obtain ⟨l,hl,K,hK⟩ := ((lim.eventually (gt_mem_nhds zero_lt_one)).and step).exists
  refine square_absorb (hB.forward (L*l)) hD (by positivity) ?_ growth hK
  change C * ((G * D)^L / q^s)^l < 1 at hl
  rw [div_pow, ← pow_mul, mul_pow, ← pow_mul, Nat.mul_comm s l, pow_mul q] at hl
  exact lt_of_eq_of_lt (by ring) hl

end QINilpotent.PaperI.Estimates.Heat.Energy
