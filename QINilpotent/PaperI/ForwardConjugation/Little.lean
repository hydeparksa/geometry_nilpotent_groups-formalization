module

public import QINilpotent.PaperI.ForwardConjugation.Compare

/-! Sublinear growth on compact word balls gives the qualitative limit on every inner ray. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {s : Rows e V} (R : Parallel e s)
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : Action G (Hilbert μ)} (T : Spatial S) (strong : S.Strong)
    {α : L →ₗ[ℝ] V →ₗ[ℝ] Hilbert μ} (mom : ∀ a v, PolyMoments μ (α a v))
    {p : ℝ≥0∞}
variable (coc : ∀ g k v, R.c α S (g*k) v =
    R.c α S g v + S.T g (R.c α S k (R.T g⁻¹ v))) {D : Subgroup G}
    (triv : ∀ g ∈ D, ∀ v, R.T g v = v)
variable {c k : ℕ} (C : CentralFiltration e c)
    {U : Submodule ℝ L} (m : e.matches D U) (hu : e.ideal U)
    {X Y : L} (hk : c ≤ k) (stop : (-s.s X)^k = 0) (hy : Y ∈ U) (v : V)

omit [IsTopologicalGroup G] in
theorem little_on_ray {a : G → ℝ} (pos : ∀ g, 0 ≤ a g) (m : e.matches D U) (hy : Y ∈ U)
    (h : ∀ B : Set D, IsCompact B → Small B (fun g : D => a g.val)) :
    Tendsto (fun r : ℝ => a (e.exp (r • Y)) / r) atTop (𝓝 0) := by
  let f (t : ℝ) : D := ⟨e.exp (t • Y),(m _).mpr (U.smul_mem t hy)⟩
  have hc : Continuous f := (e.exp.continuous.comp
    (continuous_id.smul continuous_const)).subtype_mk _
  refine tendsto_order.mpr ⟨fun _ h => ?_,fun ε hε => ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with r hr
    exact h.trans_le (div_nonneg (pos _) hr.le)
  · have hh := h _ (isCompact_Icc.image hc : IsCompact (f '' Icc 0 1)) _ (half_pos hε)
    filter_upwards [tendsto_nat_ceil_atTop.eventually hh,eventually_gt_atTop 1] with r hr h₁
    have hr' : 0 < r := by linarith
    have ht : 0 < (⌈r⌉₊ : ℝ) := hr'.trans_le (Nat.le_ceil _)
    have hmem : r / ⌈r⌉₊ ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg hr'.le ht.le,(div_le_one ht).mpr (Nat.le_ceil _)⟩
    have hv := hr _ (Set.pow_mem_pow (n := ⌈r⌉₊) (mem_image_of_mem f hmem))
    have he : (↑(f (r / ⌈r⌉₊) ^ ⌈r⌉₊) : G) = e.exp (r • Y) := by
      rw [Subgroup.coe_pow]
      change e.exp _ ^ _ = _
      rw [e.nat_pow,smul_smul,mul_div_cancel₀ _ ht.ne']
    rw [he] at hv
    rw [div_lt_iff₀ hr']
    refine hv.trans_lt ?_
    have he' : (⌈r⌉₊ : ℝ) < 2*r := by linarith [Nat.ceil_lt_add_one hr'.le]
    linarith [mul_lt_mul_of_pos_left he' hε]

end QINilpotent.PaperI.Scaling
