module

public import QINilpotent.PaperII.Kernel.Moments

/-! Paper I §3. Compact supports and derivative bounds are measured in
exponential coordinates. An order of zero imposes no cancellation. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory PaperII.Weak

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}

/-- A test supported in the logarithmic set K. -/
def Supported (K : Set L) (φ : Kernel e) : Prop :=
  tsupport (value φ) ⊆ K

/-- A common bound for all ordinary derivatives through order b. -/
def SmallTest (b : ℕ) (A : ℝ) (φ : Kernel e) : Prop :=
  ∀ j ≤ b, ∀ x : L, ‖iteratedFDeriv ℝ j (value φ) x‖ ≤ A

variable {K K' : Set L} {b b' : ℕ} {A A' : ℝ} {φ ψ : Kernel e}

theorem Supported.mono (h : Supported K φ) (hK : K ⊆ K') : Supported K' φ :=
  Subset.trans h hK

theorem Supported.smul (h : Supported K φ) (c : ℝ) : Supported K (c • φ) :=
  (tsupport_smul_subset_right (fun _ => c) (value φ)).trans h

theorem Supported.add (h : Supported K φ) (k : Supported K ψ) : Supported K (φ+ψ) :=
  (tsupport_add (value φ) (value ψ)).trans (union_subset h k)

theorem Supported.zero (K : Set L) : Supported K (0 : Kernel e) := by
  change tsupport (0 : L → ℝ) ⊆ K
  simp

theorem SmallTest.mono (h : SmallTest b A φ) (hb : b' ≤ b) (hA : A ≤ A') : SmallTest b' A' φ :=
  fun j hj x => (h j (hj.trans hb) x).trans hA

theorem SmallTest.bound (h : SmallTest b A φ) (x : L) : ‖value φ x‖ ≤ A := by
  rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ)]
  exact h _ (Nat.zero_le _) x

theorem SmallTest.nonneg (h : SmallTest b A φ) : 0 ≤ A :=
  (norm_nonneg _).trans (h.bound 0)

variable [MeasurableSpace L] {ν : Measure L} {m n : ℕ}

/-- Vanishing of ordinary moments of all degrees strictly below m. -/
def Cancels (ν : Measure L) (m : ℕ) (φ : Kernel e) : Prop :=
  ∀ p : L → ℂ, Poly m p → (∫ x, value φ x • p x ∂ν) = 0

theorem Cancels.trivial (ν : Measure L) (φ : Kernel e) : Cancels ν 0 φ := by
  intro p hp
  simp [hp.at_zero]

theorem Cancels.mono (h : Cancels ν m φ) (le : n ≤ m) : Cancels ν n φ :=
  fun p hp => h p (hp.mono le)

theorem Cancels.zero (ν : Measure L) (m : ℕ) : Cancels ν m (0 : Kernel e) := by
  intro p _
  change (∫ x, (0 : ℝ) • p x ∂ν) = 0
  simp

theorem Cancels.smul (h : Cancels ν m φ) (c : ℝ) : Cancels ν m (c • φ) := by
  intro p hp
  change (∫ x, (c * value φ x) • p x ∂ν) = 0
  simp only [mul_smul,integral_smul,h p hp,smul_zero]

end QINilpotent.PaperI.Estimates
