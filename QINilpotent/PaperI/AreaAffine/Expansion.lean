module

public import QINilpotent.PaperI.AreaAffine.Average

/-! An exact affine expansion of a cocycle from a translated smoothing test. -/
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
variable {σ : DyadicLaw G} {S : Action G (Hilbert μ)} {f : G → Hilbert μ}
    {s u : ℝ} {a b : ℕ → Hilbert μ} {B : Set G}

noncomputable def linearPart (A : ι → ℕ → Hilbert μ) (n : ℕ) (g : G) :=
  ∑ j, coord H v j g • A j n

noncomputable def coefficient (w : Family e μ) (φ : Kernel e) (j : ι) (n : ℕ) :=
  D (stratifiedLaw H) (i (v j)) w n φ

omit [FiniteDimensional ℝ L] in
theorem pair_correction (w : Family e μ) (φ : Kernel e) (g : G) (n : ℕ) :
    w n (correction H v φ g) = w n (translate (stratifiedLaw H) g φ) - w n φ -
      linearPart H v (coefficient H v w φ) n g := by
  simp only [correction,map_add,map_neg,_root_.map_sum,map_smul,linearPart,coefficient,
    D_apply,smul_neg,Finset.sum_neg_distrib,sub_eq_add_neg,neg_neg]

variable [MeasurableSpace L] [BorelSpace L] {ρ : Measure L} [IsAddHaarMeasure ρ]
variable [MeasurableSpace G] [BorelSpace G] {ν : Measure G} [IsHaarMeasure ν]
    [IsAddHaarMeasure (ν.map e.exp.symm)]

omit [FiniteDimensional ℝ L] in
theorem pair_translate (law : smoothLaw e) (σ : DyadicLaw G) (s : ℝ)
    (hf : Continuous f) (ha : Scaling.Additive S f) (hφ : massMap (ν.map e.exp.symm) φ = 1)
    (n : ℕ) (g : G) :
    paired ν (normalised σ s f) (normalised_cont σ s hf) n (translate law g φ) =
    normalised σ s f n g +
      S.T (σ.act n g) (paired ν (normalised σ s f) (normalised_cont σ s hf) n φ) := by
  let T := S.T (σ.act n g)
  let u := normalised σ s f n
  have hc : Continuous u := normalised_cont σ s hf n
  have hi := pair_int ν u hc φ
  have hm : (∫ y, φ.val y ∂ν) = 1 := (weight_mass inferInstance φ).trans hφ
  change (∫ y, φ.val (g⁻¹*y) • u y ∂ν) = u g + T (∫ y, φ.val y • u y ∂ν)
  rw [← T.integral_comp_comm hi,← integral_mul_left_eq_self (fun y => φ.val (g⁻¹*y) • u y) g]
  have hadd (y : G) : u (g*y) = u g + T (u y) := normalised_add σ s ha n g y
  simp only [inv_mul_cancel_left,hadd,smul_add,map_smul]
  rw [integral_add (pair_int ν (fun _ => u g) continuous_const φ)
    (pair_int ν (fun y => T (u y)) (T.continuous.comp hc) φ),integral_smul_const,hm,one_smul]

omit [FiniteDimensional ℝ L] in
theorem affine_expansion (σ : DyadicLaw G) (s : ℝ)
    (hf : Continuous f) (ha : Scaling.Additive S f) (hφ : massMap (ν.map e.exp.symm) φ = 1)
    (n : ℕ) (g : G) :
    let w : Family e μ := paired ν (normalised σ s f) (normalised_cont σ s hf)
    normalised σ s f n g - linearPart H v (coefficient H v w φ) n g =
      w n (correction H v φ g) + w n φ - S.T (σ.act n g) (w n φ) := by
  dsimp only
  rw [pair_correction,pair_translate _ σ s hf ha hφ]
  abel

end QINilpotent.PaperI.Areas
