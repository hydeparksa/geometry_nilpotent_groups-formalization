module

public import QINilpotent.PaperI.ReturnDrift.Box

/-! Smoothing the increment preserves the old cost and smoothing the two-box defect preserves its better cost. -/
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
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ}
    {φ ψ : Kernel e} {m : ℕ}
variable [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Action G (Hilbert μ)} {x y : Hilbert μ} {f : G → Hilbert μ}
    {s : ℝ} {α : ι → Hilbert μ}
variable [FiniteDimensional ℝ L] [IsProbabilityMeasure μ]
    {K : ℝ≥0∞ → ℝ} {a₀ b k : ℝ} {d : Mode}
variable (hf : Continuous f) (err : DefectCost σ S f s) (P : Spatial S)

omit [FiniteDimensional ℝ L] [IsProbabilityMeasure μ] in
theorem integrated_defect (ν : Measure G) [IsHaarMeasure ν]
    (σ : DyadicLaw G) (S : Action G (Hilbert μ)) (n : ℕ) (g : G) (φ : Kernel e) :
    (∫ y, φ.val y • defect S f g (σ.act n y) ∂ν) =
      smoothAt ν σ f n g φ - (∫ y, φ.val y ∂ν) • f g -
        S.T g (sampled e ν σ f hf n φ) := by
  have b := pair_int ν _ (sample_cont σ hf n) φ
  have c := pair_int ν (fun _ => f g) continuous_const φ
  have d := pair_int ν (fun y => f (g * σ.act n y))
    (hf.comp (continuous_const.mul (σ.cont n))) φ
  have e : Integrable (fun y => φ.val y • f (g * σ.act n y) - φ.val y • f g) ν := d.sub c
  change _ = _ - S.T g (∫ y, φ.val y • sample σ f n y ∂ν)
  rw [← (S.T g).integral_comp_comm b,← integral_smul_const,smoothAt,
    ← integral_sub d c,← integral_sub e ((S.T g).integrable_comp b)]
  exact integral_congr_ae (ae_of_all _ fun y => by simp only [defect,smul_sub,map_smul,sample])

include hf in
theorem smooth_box (ν : Measure G) [IsHaarMeasure ν] (old : BoxCost k (sample σ f))
    (φ : Kernel e) :
    BoxCost k (fun n g => smoothAt ν σ f n (σ.act n g) φ) := by
  intro B hB
  apply box_integrated (F := fun n g y => f (σ.act n g * σ.act n y)) ν φ
    (fun n _ => hf.comp (continuous_const.mul (σ.cont n)))
  intro J hJ
  apply ((old (B*J) (hB.mul hJ)).comp
    (D := B ×ˢ J) (i := fun _ p => p.1*p.2) (fun _ _ hp => Set.mul_mem_mul hp.1 hp.2)).congr
  intro n p _
  rw [sample,map_mul]

include err in
theorem defect_box (ν : Measure G) [IsHaarMeasure ν] (φ : Kernel e) :
    BoxCost s (fun n g => smoothAt ν σ f n (σ.act n g) φ -
      (∫ y, φ.val y ∂ν) • f (σ.act n g) - S.T (σ.act n g) (sampled e ν σ f hf n φ)) := by
  intro B hB
  simp_rw [← integrated_defect hf ν σ S]
  apply box_integrated ν φ (fun n g => (defect_cont S hf (σ.act n g)).comp (σ.cont n))
  exact fun J hJ => err _ (hB.prod hJ)

include err P in
theorem position_box (hm : ∫ y, φ.val y ∂ν = 1) (h : Paid .single s (potential ν σ hf φ)) :
    BoxCost s (fun n g => smoothAt ν σ f n (σ.act n g) φ - f (σ.act n g)) := by
  have E := defect_box hf err ν φ
  simp only [hm,one_smul] at E
  have B := shift_paid σ P h
  exact fun K hK => ((E K hK).sub (B K hK)).congr
    (fun n g _ => by simp only [potential,map_neg,sub_neg_eq_add,sub_add_cancel])

end QINilpotent.PaperI.Returns
