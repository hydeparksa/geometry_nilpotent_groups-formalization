module

public import QINilpotent.PaperI.ReturnTest.Derivative

/-! Translation of the base point differentiates the test on the right. This calculation works before any use of the cocycle identity. -/
@[expose] public section
namespace QINilpotent.PaperI.Returns
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Measure Estimates Transfer
open PaperII (Dilations Stratified OrthogonalAction)
open PaperII.OrthogonalAction (diff)
open Areas (Bound BoxCost sample sample_cont paired shifted shifted_cont atHeight atHeight_apply)
open scoped CompactlySupported

variable {G L V ι : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {σ : DyadicLaw G} {w : ι → L} {a : ι → ℝ}
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} {H : Stratified e δ i c}
    {φ ψ : Kernel e} {m : ℕ}
variable [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Action G (Hilbert μ)} {x y : Hilbert μ} {f : G → Hilbert μ}
    {s : ℝ} {α : ι → Hilbert μ}

variable (ν : Measure G) [IsHaarMeasure ν] [IsInvInvariant ν]
    (law : smoothLaw e)

theorem moving_base (k : G → Hilbert μ) (φ : Kernel e) (v : L) (t : ℝ) :
    (∫ y, φ.val y • k (e.exp (t • v) * y) ∂ν) =
      ∫ y, (PaperII.Weak.shift law (-v) t (OrthogonalAction.reflect φ)).val y • k y⁻¹ ∂ν := by
  let a := e.exp (t • v)
  have eq (y : G) : (PaperII.Weak.shift law (-v) t (OrthogonalAction.reflect φ)).val
      (a*y)⁻¹ = φ.val y := by
    rw [PaperII.Weak.shift_val,neg_smul,smul_neg,neg_neg,OrthogonalAction.reflect_val]
    change φ.val (((a * y)⁻¹ * a)⁻¹) = _
    simp [mul_assoc]
  rw [← integral_inv_eq_self (fun y =>
    (PaperII.Weak.shift law (-v) t (OrthogonalAction.reflect φ)).val y • k y⁻¹) ν,
    ← integral_mul_left_eq_self (fun y =>
      (PaperII.Weak.shift law (-v) t (OrthogonalAction.reflect φ)).val y⁻¹ • k y⁻¹⁻¹) a]
  exact integral_congr_ae (ae_of_all _ fun y => by simp only [eq,inv_inv]; rfl)

variable [FiniteDimensional ℝ L]

theorem deriv_base (hf : Continuous f) (φ : Kernel e) (v : L) (t : ℝ) :
    HasDerivAt (fun s => ∫ y, φ.val y • f (e.exp (s • v)*y) ∂ν)
      (∫ y, (diff law v φ).val y • f (e.exp (t • v)*y) ∂ν) t := by
  have : SecondCountableTopology G := e.exp.symm.secondCountableTopology
  let k : C(G,Hilbert μ) := ⟨fun y => f y⁻¹,hf.comp continuous_inv⟩
  have der := moving_vector ν law k (-v) (OrthogonalAction.reflect φ) t
  simp_rw [moving_base ν law]
  simpa only [PaperII.Weak.shift_val,map_neg,LinearMap.neg_apply,Submodule.coe_neg,
    Pi.neg_apply,neg_neg,diff,LinearMap.comp_apply,OrthogonalAction.reflect_twice] using! der

noncomputable def smoothAt (σ : DyadicLaw G) (f : G → Hilbert μ)
    (n : ℤ) (g : G) (φ : Kernel e) :=
  ∫ y, φ.val y • f (g * σ.act n y) ∂ν

omit [IsTopologicalGroup G] [IsInvInvariant ν] [FiniteDimensional ℝ L] in
theorem smoothAt_one (σ : DyadicLaw G) (hf : Continuous f) (n : ℕ) (φ : Kernel e) :
    smoothAt ν σ f n 1 φ = sampled e ν σ f hf n φ := by
  simp only [smoothAt,one_mul]
  rfl

theorem smoothAt_deriv (l : Letters σ e w a) (hf : Continuous f)
    (n : ℤ) (g : G) (j : ι) (φ : Kernel e) (t : ℝ) :
    HasDerivAt (fun s => smoothAt ν σ f n (g * e.exp (s • w j)) φ)
      (((2^n : ℝ)^a j)⁻¹ • smoothAt ν σ f n (g * e.exp (t • w j))
        (diff law (w j) φ)) t := by
  have h := deriv_base ν law (f := fun x => f (g * σ.act n x)) (hf.comp (continuous_const.mul (σ.cont n)) :
    Continuous (fun x => f (g * σ.act n x))) φ (σ.linear e (-n) (w j)) t
  have line (t : ℝ) : σ.act n (e.exp (t • σ.linear e (-n) (w j))) = e.exp (t • w j) := by
    rw [← map_smul,σ.linear_exp,σ.cancel]
  simp only [smoothAt,mul_assoc]
  simp only [map_mul,line] at h
  rw [l.scale,zpow_neg,Real.inv_rpow (by positivity),diff_smul] at h
  simp only [Submodule.coe_smul,Pi.smul_apply,smul_eq_mul,mul_smul,integral_smul] at h
  exact h

end QINilpotent.PaperI.Returns
