module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An estimate for translations in the time direction

A smoothed test vector controls the weak pairing of a time increment.
The cost of replacing it by the original vector involves the increment itself
at a smaller scale. Taking the supremum of the normalised increments absorbs
this term. The initial Lipschitz bound ensures finiteness of the supremum
and drops out of the estimate.
-/
@[expose] public section
namespace QINilpotent.PaperI.Estimates.Heat.Energy
open Set
open scoped RealInnerProductSpace

private theorem quadratic {x a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : x^2 ≤ a + 2*x*b) : x ≤ √a + 2*b := by
  by_contra! h'
  have hu : √a < x - 2*b := by linarith
  have hx : √a < x := by linarith
  have hl := mul_lt_mul_of_nonneg_of_pos' hx.le hu (Real.sqrt_nonneg a)
    ((Real.sqrt_nonneg a).trans_lt hx)
  nlinarith [Real.sq_sqrt ha]

/-- Absorb the smaller-scale term uniformly on the whole unit interval.
The bound is independent of the preliminary Lipschitz constant `D`. -/
theorem absorb {f : ℝ → ℝ} {D A B N c : ℝ}
    (hD : 0 ≤ D) (hB : 0 ≤ B) (hN : 0 ≤ N) (hc : c ∈ Ioc (0:ℝ) 1)
    (small : 2*N*√c < 1)
    (initial : ∀ t ∈ Ioc (0:ℝ) 1, f t ≤ D*t)
    (step : ∀ t ∈ Ioc (0:ℝ) 1, f t ≤ A*√t + 2*(B*t + N*f (c*t)))
    {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    f t ≤ ((A+2*B)/(1-2*N*√c))*√t := by
  let S := (fun r => f r / √r) '' Ioc (0:ℝ) 1
  have bounded : BddAbove S := by
    refine ⟨D, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    exact (div_le_iff₀ (Real.sqrt_pos.mpr hr.1)).mpr
      ((initial r hr).trans (mul_le_mul_of_nonneg_left (Real.le_sqrt_self_iff.mpr hr.2) hD))
  have bound (r) (hr : r ∈ Ioc (0:ℝ) 1) : f r ≤ sSup S * √r :=
    (div_le_iff₀ (Real.sqrt_pos.mpr hr.1)).mp (le_csSup bounded ⟨r,hr,rfl⟩)
  have sup : sSup S ≤ A + 2*B + 2*N*√c*sSup S := by
    refine csSup_le ⟨_, t, ht, rfl⟩ ?_
    rintro _ ⟨r, hr, rfl⟩
    apply (div_le_iff₀ (Real.sqrt_pos.mpr hr.1)).mpr
    have hcr : c*r ∈ Ioc (0:ℝ) 1 :=
      ⟨mul_pos hc.1 hr.1, (mul_le_of_le_one_left hr.1.le hc.2).trans hr.2⟩
    calc
      _ ≤ _ := step r hr
      _ ≤ A*√r + 2*(B*√r + N*(sSup S * √(c*r))) := by
        gcongr
        · exact Real.le_sqrt_self_iff.mpr hr.2
        · exact bound _ hcr
      _ = _ := by rw [Real.sqrt_mul hc.1.le]; ring
  apply (bound t ht).trans
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply (le_div_iff₀ (sub_pos.mpr small)).mpr
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Unitarity gives an exact polarisation identity for an orbit increment. -/
theorem increment_sq {u w : E} (unitary : ‖w‖ = ‖u‖) :
    ‖w - u‖^2 = -2 * ⟪w - u,u⟫ := by
  rw [norm_sub_sq_real,unitary,inner_sub_left,real_inner_self_eq_norm_sq]
  ring

/-- A weak estimate with the test vector `v` controls the strong increment.
The approximation error enters linearly. -/
theorem increment_le {u v w : E} {a : ℝ} (ha : 0 ≤ a) (unitary : ‖w‖ = ‖u‖)
    (weak : -⟪w-u,v⟫ ≤ a) :
    ‖w-u‖ ≤ √(2*a) + 2*‖u-v‖ := by
  apply quadratic (by positivity) (norm_nonneg _)
  have h := real_inner_le_norm (w-u) (v-u)
  rw [inner_sub_right,norm_sub_rev v u] at h
  linarith [increment_sq unitary]

/-- The largest time increment at weighted radius `t`. Here `w s` denotes
the translate of `u` by time `s` and `d` is the weight of the time letter. -/
noncomputable def oscillation (w : ℝ → E) (u : E) (d : ℕ) (t : ℝ) : ℝ :=
  sSup ((fun s => ‖w s - u‖) '' {s | |s| ≤ t^d})

variable {u : E} {w : ℝ → E} {d : ℕ} {s t a : ℝ}

omit [InnerProductSpace ℝ E] in
theorem oscillation_le (ht : 0 ≤ t) (h : ∀ s, |s| ≤ t^d → ‖w s-u‖ ≤ a) :
    oscillation w u d t ≤ a := by
  refine csSup_le ⟨_,0,?_,rfl⟩ ?_
  · simpa only [mem_ofPred_eq,abs_zero] using pow_nonneg ht d
  · rintro _ ⟨s,hs,rfl⟩
    exact h s hs

omit [InnerProductSpace ℝ E] in
theorem le_oscillation (unitary : ∀ s, ‖w s‖ = ‖u‖) (hs : |s| ≤ t^d) :
    ‖w s-u‖ ≤ oscillation w u d t := by
  refine le_csSup ⟨‖u‖ + ‖u‖,?_⟩ ⟨s,hs,rfl⟩
  rintro _ ⟨r,_,rfl⟩
  simpa only [unitary] using norm_sub_le (w r) u

/-- A weak estimate against approximate test vectors yields a strong time
estimate at every scale. For weight two the bound is of order `|s|^(1/4)`.
The initial constant `D` may depend on higher derivatives of the vector. -/
theorem time_estimate {D A B N c : ℝ}
    (hd : 0 < d) (hD : 0 ≤ D) (hA : 0 ≤ A) (hB : 0 ≤ B) (hN : 0 ≤ N)
    (hc : c ∈ Ioc (0:ℝ) 1) (small : 2*N*√c < 1)
    (unitary : ∀ s, ‖w s‖ = ‖u‖)
    (smooth : ∀ s, |s| ≤ 1 → ‖w s-u‖ ≤ D*|s|)
    (test : ∀ t ∈ Ioc (0:ℝ) 1, ∀ s, |s| ≤ t^d →
      ∃ v : E, -⟪w s-u,v⟫ ≤ A*t ∧ ‖u-v‖ ≤ B*t + N*oscillation w u d (c*t))
    (ht : t ∈ Ioc (0:ℝ) 1) (hs : |s| ≤ t^d) :
    ‖w s-u‖ ≤ ((√(2*A)+2*B)/(1-2*N*√c))*√t := by
  apply (le_oscillation unitary hs).trans
  refine absorb hD hB hN hc small ?_ ?_ ht
  · intro r hr
    apply oscillation_le hr.1.le
    intro z hz
    have hz' := hz.trans (pow_le_of_le_one hr.1.le hr.2 hd.ne')
    exact (smooth z (hz'.trans hr.2)).trans (mul_le_mul_of_nonneg_left hz' hD)
  · intro r hr
    apply oscillation_le hr.1.le
    intro z hz
    obtain ⟨v,hv,he⟩ := test r hr z hz
    have bound := increment_le (mul_nonneg hA hr.1.le) (unitary z) hv
    rw [← mul_assoc,Real.sqrt_mul (by positivity : 0 ≤ 2*A)] at bound
    exact bound.trans (add_le_add_right (mul_le_mul_of_nonneg_left he (by norm_num)) _)

end QINilpotent.PaperI.Estimates.Heat.Energy
