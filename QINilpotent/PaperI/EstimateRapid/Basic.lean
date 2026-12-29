module

public import QINilpotent.PaperI.EstimateTests.Fields
public import QINilpotent.Common.Polynomial.Regularity
public import Mathlib.Analysis.Distribution.TemperateGrowth

/-! Uniform Schwartz bounds, with polynomial dependence on an auxiliary
parameter. The degree of growth may depend on the seminorm. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff

variable {I : Type*} {z : I → ℝ} {E F W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem absorb_power (A : ℝ) : ∃ d : ℕ, ∀ t : ℝ, A ≤ (2+|t|)^d := by
  obtain ⟨d,_,h⟩ := exists_nat_pow_near (le_max_left 1 A) (by norm_num : (1:ℝ) < 2)
  exact ⟨d+1,fun t => ((le_max_right _ _).trans h.le).trans (pow_le_pow_left₀ (by norm_num) (by simp) _)⟩

/-- A family of Schwartz functions. Taking `z = 0` means a bounded family. -/
structure Rapid (z : I → ℝ) (f : I → E → F) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (f i)
  bound : ∀ k n : ℕ, ∃ d : ℕ, ∀ i j, j ≤ n → ∀ x : E,
    (1+‖x‖)^k * ‖iteratedFDeriv ℝ j (f i) x‖ ≤ (2+|z i|)^d

variable {f : I → E → F}

theorem Rapid.of_bound (hs : ∀ i, ContDiff ℝ ∞ (f i))
    (h : ∀ k n : ℕ, ∃ (d : ℕ) (C : ℝ), ∀ i x,
      (1+‖x‖)^k * ‖iteratedFDeriv ℝ n (f i) x‖ ≤ C * (2+|z i|)^d) :
    Rapid z f := by
  refine ⟨hs,fun k n => ?_⟩
  choose d C b using h k
  choose e he using fun i => absorb_power (C i)
  let r (i : ℕ) := e i + d i
  refine ⟨(Finset.range (n+1)).sup r,fun i j hj x => (b j i x).trans ?_⟩
  have le : r j ≤ (Finset.range (n+1)).sup r := Finset.le_sup (by simpa using hj)
  refine le_trans ?_ (pow_le_pow_right₀ (by linarith [abs_nonneg (z i)] :
    1 ≤ 2+|z i|) le)
  rw [show r j = e j + d j from rfl, pow_add]
  exact mul_le_mul_of_nonneg_right (he j _) (by positivity)

theorem Rapid.reindex {J : Type*} (h : Rapid z f) (s : J → I) :
    Rapid (fun i => z (s i)) (fun i => f (s i)) := by
  refine ⟨fun i => h.smooth _,fun k n => ?_⟩
  obtain ⟨d,hd⟩ := h.bound k n
  exact ⟨d,fun i => hd _⟩

theorem Rapid.enlarge (h : Rapid (fun _ : I => 0) f) (z : I → ℝ) : Rapid z f := by
  refine ⟨h.smooth,fun k n => ?_⟩
  obtain ⟨d,hd⟩ := h.bound k n
  refine ⟨d,fun i j hj x => (hd i j hj x).trans ?_⟩
  exact pow_le_pow_left₀ (by norm_num) (by simp) _

theorem Rapid.jet (h : Rapid z f) (k n : ℕ) :
    ∃ d : ℕ, ∀ i j, j ≤ n → ∀ x : E,
      ‖iteratedFDeriv ℝ j (f i) x‖ ≤ (2+|z i|)^d / (1+‖x‖)^k := by
  obtain ⟨d,hd⟩ := h.bound k n
  exact ⟨d,fun i j hj x => (le_div_iff₀ (by positivity)).mpr
    (by rw [mul_comm]; exact hd i _ hj _)⟩

theorem Rapid.derivative (h : Rapid z f) : Rapid z (fun i => fderiv ℝ (f i)) := by
  refine ⟨fun i => (h.smooth i).fderiv_right (by simp),fun k n => ?_⟩
  obtain ⟨d,hd⟩ := h.bound k (n+1)
  exact ⟨d,fun i j hj x => by
    rw [norm_iteratedFDeriv_fderiv]
    exact hd i _ (Nat.succ_le_succ hj) x⟩

theorem polynomial_temperate [FiniteDimensional ℝ E] {p : E → F} (h : PolynomialMap p) :
    Function.HasTemperateGrowth p := by
  induction h with
  | const => exact Function.HasTemperateGrowth.const _
  | add _ _ h g => exact h.add g
  | factor l _ h => exact l.toContinuousLinearMap.hasTemperateGrowth.smul h

end QINilpotent.PaperI.Estimates
