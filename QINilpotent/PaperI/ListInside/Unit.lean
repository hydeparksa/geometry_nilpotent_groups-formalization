module

public import QINilpotent.PaperI.ListTransfer.Weight

/-! Linearising a finite square function on the Hilbert lattice. -/
@[expose] public section
namespace QINilpotent.PaperI.Transfer
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Measure PaperII
open scoped CompactlySupported

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {x : Hilbert μ} {u : ℕ → Hilbert μ} {s : Finset ℕ}
    {w : Ω → ℝ} (m : Measurable w) (b : ∀ ω, |w ω| ≤ 1)

include m b in
theorem weighted_mem (x : Hilbert μ) : MemLp (fun ω => w ω * x ω) 2 μ := by
  apply (Lp.memLp x).mono
    (m.mul (Lp.stronglyMeasurable x).measurable).aestronglyMeasurable
  refine ae_of_all _ fun ω => ?_
  rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (b ω)

noncomputable def piecewise (x : Hilbert μ) := (weighted_mem m b x).toLp _

theorem piecewise_ae (x : Hilbert μ) :
    (piecewise m b x : Ω → ℝ) =ᵐ[μ] fun ω => w ω * x ω := MemLp.coeFn_toLp _

noncomputable def multiply : Hilbert μ →L[ℝ] Hilbert μ :=
  let v : Hilbert μ →ₗ[ℝ] Hilbert μ := {
    toFun x := piecewise m b x
    map_add' x y := by
      apply Lp.ext
      filter_upwards [piecewise_ae m b (x+y),Lp.coeFn_add x y,piecewise_ae m b x,piecewise_ae m b y,
        Lp.coeFn_add (piecewise m b x) (piecewise m b y)] with ω e u a c k
      simp only [e,k,Pi.add_apply,a,c,u,mul_add]
    map_smul' c x := by
      apply Lp.ext
      filter_upwards [piecewise_ae m b (c • x),Lp.coeFn_smul c x,piecewise_ae m b x,
        Lp.coeFn_smul c (piecewise m b x)] with ω e u a k
      simp only [e,k,Pi.smul_apply,a,u,smul_eq_mul,RingHom.id_apply,mul_left_comm] }
  v.mkContinuous 1 (by
    intro x
    rw [one_mul]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [piecewise_ae m b x] with ω e
    change ‖piecewise m b x ω‖ ≤ ‖x ω‖
    rw [e,norm_mul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (b ω))

theorem multiply_ae (x : Hilbert μ) :
    (multiply m b x : Ω → ℝ) =ᵐ[μ] fun ω => w ω * x ω := piecewise_ae m b x

noncomputable def unitWeight (s : Finset ℕ) (u : ℕ → Hilbert μ) (i : ℕ) (ω : Ω) :=
  if i ∈ s then u i ω / squareNorm s (fun n => (u n : Ω → ℝ)) ω else 0

theorem unit_meas (s : Finset ℕ) (u : ℕ → Hilbert μ) (i : ℕ) : Measurable (unitWeight s u i) := by
  change Measurable (fun ω => unitWeight s u i ω)
  by_cases h : i ∈ s
  · simp only [unitWeight,h,ite_true,squareNorm]
    exact (Lp.stronglyMeasurable _).measurable.div (Real.continuous_sqrt.measurable.comp
      (Finset.measurable_fun_sum _ fun _ _ => (Lp.stronglyMeasurable _).measurable.pow_const 2))
  simp only [unitWeight,h,ite_false]
  exact measurable_const

theorem unit_sum (s : Finset ℕ) (u : ℕ → Hilbert μ) (ω : Ω) :
    ∑ i ∈ s, unitWeight s u i ω ^ 2 ≤ 1 := by
  calc
    _ = ∑ i ∈ s, (u i ω)^2 / (Real.sqrt (∑ j ∈ s, u j ω ^ 2))^2 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [unitWeight,hi,ite_true,squareNorm,div_pow]
    _ ≤ 1 := by
      rw [← Finset.sum_div,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      exact div_self_le_one _

theorem unit_bound (s : Finset ℕ) (u : ℕ → Hilbert μ) (i : ℕ) (ω : Ω) :
    |unitWeight s u i ω| ≤ 1 := by
  by_cases h : i ∈ s
  · rw [← sq_le_sq₀ (abs_nonneg _) zero_le_one,sq_abs,one_pow]
    exact (Finset.single_le_sum (fun j _ => sq_nonneg (unitWeight s u j ω)) h).trans (unit_sum _ _ _)
  simp [unitWeight,h]

end QINilpotent.PaperI.Transfer
