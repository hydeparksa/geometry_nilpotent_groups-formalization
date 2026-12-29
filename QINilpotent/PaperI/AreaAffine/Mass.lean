module

public import QINilpotent.PaperI.AreaAffine.Family
public import QINilpotent.PaperI.EstimateFlux.Right
public import QINilpotent.PaperI.ListTransfer.Weight

/-! Translating a test adds only the corresponding multiple of its mass to a first moment. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

open Estimates Transfer PaperII.Weak Measure
open PaperII
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ}
    {ι : Type*} [Fintype ι] (H : Stratified e δ i c) (v : Basis ι ℝ V)
    {w : Family e μ} {φ : Kernel e}
variable [MeasurableSpace L] [BorelSpace L] {ρ : Measure L} [IsAddHaarMeasure ρ]

theorem field_mass (a : V) (φ : Kernel e) :
    massMap ρ (testField (stratifiedLaw H) univ (i a) φ) = 0 := by
  let p := fun _ : L => (1 : ℂ)
  have hc : Continuous p := continuous_const
  have hr : Represents ρ (density (e := e) (Ω := univ) ρ hc) p :=
    ⟨contDiff_const,fun _ => rfl⟩
  have eq := (hr.left H (mem_first_stratum _ _ a)).2 φ
  rw [weakField_apply,density_const] at eq
  have hz : leftDeriv e (i a) p = 0 := by
    funext x
    simp [leftDeriv,field,gradient,p]
  rw [hz] at eq
  simpa only [Pi.zero_apply,smul_zero,integral_zero,neg_eq_zero,smul_eq_zero,
    one_ne_zero,or_false] using! eq

variable [MeasurableSpace G] [BorelSpace G] {ν : Measure G} [IsHaarMeasure ν]
    [IsAddHaarMeasure (ν.map e.exp.symm)]

omit [FiniteDimensional ℝ L] [IsAddHaarMeasure (ν.map e.exp.symm)] in
theorem translate_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (law : smoothLaw e) (φ : Kernel e) (g : G) (f : L → E) :
    (∫ x, value (translate law g φ) x • f x ∂ν.map e.exp.symm) =
      ∫ x, value φ x • f (e.product (e.exp.symm g,x)) ∂ν.map e.exp.symm := by
  rw [e.exp.symm.measurableEmbedding.integral_map,e.exp.symm.measurableEmbedding.integral_map,
    ← integral_mul_left_eq_self _ g]
  simp [value,translate_val,ExpChart.product]

omit [FiniteDimensional ℝ L] in
theorem translate_mass (law : smoothLaw e) (φ : Kernel e) (g : G) :
    massMap (ν.map e.exp.symm) (translate law g φ) = massMap (ν.map e.exp.symm) φ := by
  simpa only [smul_eq_mul,mul_one] using!
    translate_integral (ν := ν) law φ g (fun _ => (1 : ℝ))

theorem translate_moment (law : smoothLaw e) (φ : Kernel e) (g : G) (l : Dual ℝ V) :
    density (ν.map e.exp.symm) (generatorCoord H l).continuous (translate law g φ) =
    massMap (ν.map e.exp.symm) φ • generatorCoord H l (e.exp.symm g) +
      density (ν.map e.exp.symm) (generatorCoord H l).continuous φ := by
  let p := generatorCoord H l
  have add (x : L) : p (e.product (e.exp.symm g,x)) = p (e.exp.symm g) + p x := by
    change (l (H.first _) : ℂ) = (l (H.first _) : ℂ) + (l (H.first _) : ℂ)
    rw [H.first_product,map_add,Complex.ofReal_add]
  refine (translate_integral (ν := ν) law φ g p).trans ?_
  simp_rw [add,smul_add]
  rw [integral_add (pairing_integrable _ φ continuous_const)
    (pairing_integrable _ φ p.continuous),integral_smul_const]
  rfl

end QINilpotent.PaperI.Areas
