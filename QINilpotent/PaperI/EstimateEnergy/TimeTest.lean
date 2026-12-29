module

public import QINilpotent.PaperI.EstimateEnergy.TimeTravel

/-!
# The time estimate with no mollifier hypotheses

The radius of the test kernel is a small fixed fraction of the working
radius. This fraction depends on the kernel and its word length, never
on the vector. The resulting constant involves only the fixed data.
-/
@[expose] public section
namespace QINilpotent.PaperI.Estimates.Heat.Energy
open Set MeasureTheory Measure PaperII PaperII.Weak Cuts OrthogonalAction Powers Module
open scoped Pointwise

universe u

variable {G : Type*} [Group G] [MetricSpace G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Action G E} (hS : S.Strong) (A : GradedScale e)
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
    [IsTopologicalGroup G] [IsInvInvariant μ] [SecondCountableTopology G]
    [CompleteSpace E] [FiniteDimensional ℝ L]
    {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {d : ℕ}
    (H : Stratified e δ i d) (b : Basis ι ℝ V)

private theorem small_scale {N : ℝ} (hN : 0 ≤ N) :
    ∃ c ∈ Ioc (0:ℝ) 1, 2*N*√c < 1 := by
  have p : 0 < 2*N+1 := by positivity
  have hi := inv_pos.mpr p
  refine ⟨((2*N+1)⁻¹)^2,⟨by positivity, pow_le_one₀ hi.le
    (inv_le_one_of_one_le₀ (by linarith))⟩,?_⟩
  rw [Real.sqrt_sq hi.le,← div_eq_mul_inv,div_lt_one p]
  linarith

include hS H μ in
/-- Uniform gain in the time direction. The spatial axes and all auxiliary
axes have controlled first derivatives. On the time axis only the combined
heat row has to be bounded, even though its separate derivatives exist. -/
theorem time_gain (I : Finset ι) (Y : L) {a : ℕ} (ha : 0 < a)
    (hx : ∀ r > 0, ∀ j ∈ I, A.act r (i (b j)) = r^a • i (b j))
    (hy : ∀ r > 0, A.act r Y = r^(a*2) • Y) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {f y : E} {x xx : ι → E} {M t s : ℝ},
      S.HasD e Y f y →
      (∀ j ∈ I, S.HasD e (i (b j)) (x j) (xx j)) →
      (∀ j, i (b j) = Y ∨ ∃ (k : ℕ) (v : E), 0 < k ∧
        (∀ r > 0, A.act r (i (b j)) = r^k • i (b j)) ∧ S.HasD e (i (b j)) f v ∧ ‖v‖ ≤ M) →
      ‖f‖ ≤ M → ‖y + ∑ j ∈ I, xx j‖ + ∑ j ∈ I, ‖x j‖ ≤ M →
      t ∈ Ioc (0:ℝ) 1 → |s| ≤ t^(a*2) →
      ‖S.T (e.exp (s • Y)) f-f‖ ≤ K*M*√t := by
  obtain ⟨φ,mass⟩ := unit_kernel μ e
  obtain ⟨n,cover⟩ := steps_compact_box H b (test_compact φ)
  let N := cost μ φ * n
  have hN : 0 ≤ N := mul_nonneg (cost_nonneg _ _) (Nat.cast_nonneg _)
  obtain ⟨c,hc,small⟩ := small_scale hN
  obtain ⟨C,hC,tests⟩ := average_tests hS A μ H.smooth I (fun j => i (b j)) Y φ a hc.1 hx hy
  have hp := sub_pos.mpr small
  refine ⟨(√(2*C)+2*N)/(1-2*N*√c),by positivity,?_⟩
  intro f y x xx M t s ht hxx axes hf hM hr hs
  have hm := (norm_nonneg _).trans hf
  apply (time_from_heat ha ht hxx (mul_nonneg hN hm) (mul_nonneg hC (norm_nonneg f))
    hN hc small ?_ hr hs).trans
  · have hh : √(2*((‖y + ∑ j ∈ I, xx j‖ + ∑ j ∈ I, ‖x j‖)*(C*‖f‖))) ≤ √(2*C)*M := by
      calc
        _ ≤ √(2*(M*(C*M))) := by gcongr
        _ = _ := by
          rw [show 2*(M*(C*M)) = (2*C)*M^2 by ring,Real.sqrt_mul (by positivity),Real.sqrt_sq hm]
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    rw [div_mul_eq_mul_div,add_mul (√(2*C)) (2*N),mul_assoc 2 N M]
    exact div_le_div_of_nonneg_right (add_le_add_left hh _) hp.le
  · intro r hr
    let v := (scaledAction hS A (c*r)).average μ φ f
    obtain ⟨hv,hd⟩ := tests f r hr.1
    refine ⟨v,hv,?_,hd⟩
    have hc' : c*r ∈ Ioc (0:ℝ) 1 :=
      ⟨mul_pos hc.1 hr.1,(mul_le_of_le_one_left hr.1.le hc.2).trans hr.2⟩
    apply (average_error hS A μ mass cover hy hc' hm axes).trans
    change N * (M*(c*r)+_) ≤ N*M*r + N*_
    rw [mul_add,mul_assoc N M]
    exact add_le_add_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hr.1.le hc.2) hm) hN) _

include hS H in
/-- Uniform approximation by any prescribed compact kernel of mass one. -/
theorem average_gain (I : Finset ι) (Y : L) {a : ℕ} (ha : 0 < a)
    (hx : ∀ r > 0, ∀ j ∈ I, A.act r (i (b j)) = r^a • i (b j))
    (hy : ∀ r > 0, A.act r Y = r^(a*2) • Y)
    (φ : Kernel e) (mass : (∫ g, φ.val g ∂μ) = 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {f y : E} {x xx : ι → E} {M t : ℝ},
      S.HasD e Y f y →
      (∀ j ∈ I, S.HasD e (i (b j)) (x j) (xx j)) →
      (∀ j, i (b j) = Y ∨ ∃ (k : ℕ) (v : E), 0 < k ∧
        (∀ r > 0, A.act r (i (b j)) = r^k • i (b j)) ∧ S.HasD e (i (b j)) f v ∧ ‖v‖ ≤ M) →
      ‖f‖ ≤ M → ‖y + ∑ j ∈ I, xx j‖ + ∑ j ∈ I, ‖x j‖ ≤ M →
      t ∈ Ioc (0:ℝ) 1 →
      ‖f - (scaledAction hS A t).average μ φ f‖ ≤ B*M*√t := by
  obtain ⟨K,hK,gain⟩ := time_gain hS A μ H b I Y ha hx hy
  obtain ⟨n,cover⟩ := steps_compact_box H b (test_compact φ)
  have hc := cost_nonneg μ φ
  refine ⟨cost μ φ * n * (1+K),by positivity,?_⟩
  intro f y x xx M t ht hxx axes hf hM hr
  have hm := (norm_nonneg _).trans hf
  apply (average_error hS A μ mass cover hy hr hm axes).trans
  refine le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (Real.le_sqrt_self_iff.mpr hr.2) hm)
      (oscillation_le hr.1.le fun z hz => gain ht hxx axes hf hM hr hz)) (by positivity)) ?_
  exact le_of_eq (by ring)

end QINilpotent.PaperI.Estimates.Heat.Energy
