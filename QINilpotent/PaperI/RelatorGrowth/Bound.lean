module

public import QINilpotent.PaperI.RelatorGrowth.Restricted

/-! Uniform cubic bounds in the free algebra. Absorb the size of the logarithm in the radius, so that one polynomial in p works throughout. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise

universe u
variable {Ω T : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A R M : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group R] [TopologicalSpace R] [IsTopologicalGroup R]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    {d : ExpChart R M} {m : ℕ} (Q : CentralFiltration d m)
    {a : ExpChart A T} {n : ℕ} (P : CentralFiltration a n)
    {F : Cocycle μ A d}
    {θ : T →ₗ[ℝ] Values M (Hilbert μ)}

variable {U : Submodule ℝ T} {N : Submodule ℝ M} {J : Subgroup A} {K : Subgroup R}
    (mJ : a.matches J U) (mK : d.matches K N)
    (Y : Split (restrict P mJ)) (X : Split (restrict Q mK))
    (s : Cocycle.InnerComparison mJ mK P Q Y X F θ)
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z] (q : M →ₗ[ℝ] Z)
    (hc : OnCompacts μ F.b)
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L] {e : ExpChart G L}
    {u : G →* A} (hu : Continuous u) (into : ∀ g, u g ∈ J)

structure CubicBound (μ : Measure Ω) (D : Submodule ℝ L) (a : ℝ) (x : L → Ω → Z) : Prop where
  all : ∀ l : Dual ℝ Z, ∀ y, HasMoments μ (fun ω => l (x y ω))
  estimate : ∀ l : Dual ℝ Z, ∃ K : ℝ≥0∞ → ℝ, Allowance K ∧
    ∀ y ∈ D, ∀ r : ℝ, 1 ≤ r → ‖y‖ ≤ r^3 → ∀ p : ℝ≥0∞, 2 ≤ p → p ≠ ∞ →
      lpNorm (fun ω => l (x y ω)) p μ ≤ K p * r^a

include s hc hu into in
theorem relator_bound {k j : ℕ} (kills : ∀ v ∈ series (restrict Q mK) k, q v.val = 0)
    {D : Submodule ℝ L} (deep : ∀ y ∈ D, innerMap (e := e) P mJ hu into y ∈
      series (restrict P mJ) j) :
    CubicBound μ D (3*(k:ℝ)/(j+1 : ℝ)) (fun y ω => q (F.b (u (e.exp y)) ω)) := by
  refine ⟨fun l y => (F.moments _).linear (l.comp q),fun l => ?_⟩
  let f := innerMap (e := e) P mJ hu into
  have cmp := (isCompact_closedBall (0 : L) 1).image f.continuous_of_finiteDimensional
  obtain ⟨B,hB,b⟩ := cubic_power Y (Nat.cast_nonneg k)
    (inner_power Q P mJ mK Y X s q hc kills l) j cmp
  refine ⟨B,hB,fun y hy r hr h p hp ht => ?_⟩
  have hr' := zero_lt_one.trans_le hr
  let z := (r^3)⁻¹ • y
  have hz : z ∈ Metric.closedBall (0 : L) 1 := by
    dsimp only [z]
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (by positivity),inv_mul_le_iff₀ (by positivity),mul_one]
    exact h
  have he : a.exp (r^3 • (f z).val) = u (e.exp y) := by
    dsimp only [f,z]
    rw [innerMap_exp P mJ hu into,smul_smul,mul_inv_cancel₀ (by positivity),one_smul]
  have bb := b (f z) (mem_image_of_mem f hz) (deep z (D.smul_mem _ hy)) r hr p hp ht
  rw [← he]
  exact bb

end QINilpotent.PaperI.Geometry
