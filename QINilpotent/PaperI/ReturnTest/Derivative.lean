module

public import QINilpotent.PaperI.ReturnTest.Resize

/-! The right derivative commutes with the list dilation, with the expected change of vector. -/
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

variable (σ : DyadicLaw G) (law : smoothLaw e)

theorem resize_field (r : ℤ) (v : L) (φ : Kernel e) :
    resize σ r (testField law univ v φ) =
      testField law univ (σ.linear e r v) (resize σ r φ) := by
  apply Subtype.ext
  funext g
  have t := (field_zero law (test_smooth φ) (σ.act (-r) g) v).const_mul (σ.factor e r)
  have d := field_zero law (test_smooth (resize σ r φ)) g (σ.linear e r v)
  have line (t : ℝ) : σ.act (-r) (e.exp (t • σ.linear e r v)) = e.exp (t • v) := by
    rw [← map_smul,σ.linear_exp,σ.inv]
  simp only [resize_val,map_mul,line] at d
  exact t.unique d

theorem resize_diff (r : ℤ) (v : L) (φ : Kernel e) :
    resize σ r (diff law v φ) = diff law (σ.linear e r v) (resize σ r φ) := by
  rw [diff,LinearMap.comp_apply,LinearMap.comp_apply,resize_reflect,
    resize_field,resize_reflect]
  rfl

theorem diff_smul (t : ℝ) (v : L) (φ : Kernel e) :
    diff law (t • v) φ = t • diff law v φ := by
  simp only [diff,map_smul,LinearMap.comp_apply,LinearMap.smul_apply]

omit [IsTopologicalGroup G] in
theorem resize_smul (r : ℤ) (t : ℝ) (φ : Kernel e) :
    resize σ r (t • φ) = t • resize σ r φ := by
  apply Subtype.ext
  funext g
  simp only [resize_val,Submodule.coe_smul,Pi.smul_apply,smul_eq_mul,mul_left_comm]

variable [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Action G (Hilbert μ)} {x y : Hilbert μ} {f : G → Hilbert μ}
    {s : ℝ} {α : ι → Hilbert μ}
variable [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]

omit [IsTopologicalGroup G] in
theorem sampled_succ (hν : IsAddHaarMeasure (ν.map e.exp.symm))
    (hf : Continuous f) (n : ℕ) (φ : Kernel e) :
    sampled e ν σ f hf (n+1) φ = sampled e ν σ f hf n (resize σ 1 φ) := by
  change (∫ g, φ.val g • f (σ.act (↑(n+1 : ℕ)) g) ∂ν) =
    ∫ g, σ.expand e 1 (weight φ) g • sample σ f n g ∂ν
  rw [σ.expand_integral e hν]
  simp only [weight_val,sample,Nat.cast_add,Nat.cast_one,σ.add]

end QINilpotent.PaperI.Returns
