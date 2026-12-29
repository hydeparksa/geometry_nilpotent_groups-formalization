module

public import QINilpotent.PaperI.EstimateRapid.Linear
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport

/-! Schwartz functions and uniform bounds. All spaces of test functions are
taken over the real field. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff SchwartzMap

variable {I : Type*} {z : I → ℝ} {E F W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Forget the parameter bound. -/
noncomputable def Rapid.schwartz {f : I → E → F} (h : Rapid z f) (i : I) : 𝓢(E, F) where
  toFun := f i
  smooth' := h.smooth i
  decay' k n := by
    obtain ⟨d,hd⟩ := h.bound k n
    exact ⟨_, fun x => le_trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg x) (le_add_of_nonneg_left zero_le_one) k)
      (norm_nonneg _)) (hd i n le_rfl x)⟩

theorem Rapid.schwartz_apply {f : I → E → F} (h : Rapid z f) (i : I) (x : E) :
    h.schwartz i x = f i x := rfl

theorem Rapid.constant (z : I → ℝ) (g : 𝓢(E, F)) : Rapid z (fun _ => (g : E → F)) := by
  refine ⟨fun _ => g.smooth',fun k n => ?_⟩
  let m := (k,n)
  obtain ⟨d,hd⟩ := absorb_power
    (2^k * ((Finset.Iic m).sup (fun p => SchwartzMap.seminorm ℝ p.1 p.2)) g)
  exact ⟨d,fun i j hj x => (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
    (m := m) (k := k) le_rfl hj g x).trans (hd _)⟩

theorem Rapid.compact (z : I → ℝ) {g : E → F} (hg : HasCompactSupport g)
    (sm : ContDiff ℝ ∞ g) : Rapid z (fun _ => g) :=
  Rapid.constant z (hg.toSchwartzMap sm)

theorem Rapid.unit (g : 𝓢(E, F)) : Rapid (fun _ : Unit => 0) (fun _ => (g : E → F)) :=
  Rapid.constant _ _

/-- A fixed box of weighted jets. -/
def JetBound (m : ℕ) (C : ℝ) (f : E → F) : Prop :=
  ∀ j ≤ m, ∀ x, (1+‖x‖)^m * ‖iteratedFDeriv ℝ j f x‖ ≤ C

theorem Rapid.box {f : I → E → F} (h : Rapid z f) (m : ℕ) :
    ∃ d : ℕ, ∀ i, JetBound m ((2+|z i|)^d) (f i) := h.bound m m

theorem JetBound.weaken {m n : ℕ} {C D : ℝ} {f : E → F}
    (h : JetBound m C f) (le : n ≤ m) (ld : C ≤ D) : JetBound n D f := by
  intro j hj x
  exact le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by simp : 1 ≤ 1 + ‖x‖) le) (norm_nonneg _))
    ((h j (hj.trans le) x).trans ld)

theorem JetBound.smul {m : ℕ} {C : ℝ} {f : E → F} (h : JetBound m C f)
    (sm : ContDiff ℝ ∞ f) (r : ℝ) : JetBound m (|r| * C) (r • f) := by
  intro j hj x
  change _ * ‖iteratedFDeriv ℝ j (fun t => r • f t) x‖ ≤ _
  rw [jet_smul sm,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h _ hj _) (abs_nonneg _)

end QINilpotent.PaperI.Estimates
