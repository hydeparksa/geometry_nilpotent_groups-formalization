module

public import QINilpotent.PaperI.AreaHigh.Maximal

/-! A scalar generator coordinate and a maximal coefficient preserve high estimates. -/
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
variable {A : ι → ℕ → Hilbert μ} {F : ℕ → G → Hilbert μ}
variable [MeasurableSpace L] [BorelSpace L] {ρ : Measure L} [IsAddHaarMeasure ρ]
variable [MeasurableSpace G] [BorelSpace G] {ν : Measure G} [IsFiniteMeasureOnCompacts ν]

omit [Fintype ι] in
theorem coord_high (r : ∀ n, Continuous (F n)) (j : ι)
    (h : High (e := e) (Square μ) ρ (paired ν F r)) :
    High (e := e) (Square μ) ρ (paired ν (fun n g => coord H v j g • F n g)
      (fun n => (coord_continuous H v j).smul (r n))) := by
  let p := ((v.coord j).comp H.first).toContinuousLinearMap
  have sc : Scales e δ 1 0 (⇑p) := by
    intro t ht x
    change t^0 • v.coord j (H.first _) = t^1 • v.coord j (H.first _)
    rw [pow_zero,one_smul,pow_one,H.first_scale ht,map_smul]
  convert h.times (squareCosts μ) H p.contDiff sc using 1
  funext n
  apply LinearMap.ext
  intro ψ
  rw [Estimates.act_apply,paired,paired,pair_apply,pair_apply]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  have eq := timesTest_value p.contDiff ψ (e.exp.symm g)
  simp only [value,e.exp.apply_symm_apply] at eq
  dsimp only
  rw [eq,mul_smul,smul_comm (ψ.val g)]
  rfl

variable [IsProbabilityMeasure μ]

theorem linear_high (r : ∀ n, Regular (F n)) (k : ∀ j, Maximal (A j))
    (h : High (e := e) (Square μ) ρ (paired ν F (fun n => (r n).continuous)))
    (rl : ∀ n, Regular (linearPart H v A n)) :
    High (e := e) (Square μ) ρ (paired ν (fun n g => product (linearPart H v A n g) (F n g))
      (fun n => ((rl n).product (r n)).continuous)) := by
  let U := fun j n g => coord H v j g • product (A j n) (F n g)
  have hc : ∀ j n, Continuous (U j n) := fun j n =>
    (coord_continuous H v j).smul (((Regular.fixed ((k j).poly n).all).product (r n)).continuous)
  have he (n : ℕ) (g : G) : product (linearPart H v A n g) (F n g) = ∑ j, U j n g := by
    rw [linearPart,product_sum _ (fun j => (show All (A j n) from
      ((k j).poly n).all).smul _) ((r n).all g)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [product_comm,product_smul ((r n).all g) ((k j).poly n).all,product_comm]
  rw [paired_congr (hU := fun n => continuous_finsetSum _ (fun j _ => hc j n)) he,
    paired_sum _ hc]
  exact High.sum (squareCosts μ) Finset.univ fun j _ =>
    coord_high H v _ j (maximal_high r (k j) h)

end QINilpotent.PaperI.Areas
