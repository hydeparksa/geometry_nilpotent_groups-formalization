module

public import QINilpotent.PaperI.AreaBoxes.Affine

/-! Linearity of the paired distribution, including scale-dependent scalar factors. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

open Estimates Transfer PaperII.Weak Measure
open PaperII

variable {G L : Type*} [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {F U : ℕ → G → Hilbert μ} {w : Family e μ}
    {X : L} {x : Hilbert μ} {a : ℕ → Hilbert μ}
variable [MeasurableSpace G] [BorelSpace G] {ν : Measure G} [IsFiniteMeasureOnCompacts ν]

theorem paired_congr {hF : ∀ n, Continuous (F n)} {hU : ∀ n, Continuous (U n)}
    (h : ∀ n g, F n g = U n g) :
    paired (e := e) ν F hF = paired ν U hU := by
  have he : F = U := funext fun n => funext (h n)
  subst U
  rfl

theorem paired_zero :
    paired (e := e) (μ := μ) ν (fun _ _ => 0) (fun _ => continuous_const) = 0 := by
  funext n
  apply LinearMap.ext
  intro φ
  simp only [paired,pair_apply,smul_zero,integral_zero,Pi.zero_apply,LinearMap.zero_apply]

theorem paired_add (hF : ∀ n, Continuous (F n)) (hU : ∀ n, Continuous (U n)) :
    paired (e := e) ν (fun n g => F n g + U n g) (fun n => (hF n).add (hU n)) =
      paired ν F hF + paired ν U hU := by
  funext n
  apply LinearMap.ext
  intro φ
  simp only [paired,pair_apply,Pi.add_apply,LinearMap.add_apply,smul_add]
  exact integral_add (pair_int ν _ (hF n) φ) (pair_int ν _ (hU n) φ)

theorem paired_sub (hF : ∀ n, Continuous (F n)) (hU : ∀ n, Continuous (U n)) :
    paired (e := e) ν (fun n g => F n g - U n g) (fun n => (hF n).sub (hU n)) =
      paired ν F hF - paired ν U hU := by
  funext n
  apply LinearMap.ext
  intro φ
  simp only [paired,pair_apply,Pi.sub_apply,LinearMap.sub_apply,smul_sub]
  exact integral_sub (pair_int ν _ (hF n) φ) (pair_int ν _ (hU n) φ)

theorem paired_smul (hF : ∀ n, Continuous (F n)) (a : ℕ → ℝ) :
    paired (e := e) ν (fun n g => a n • F n g) (fun n => (hF n).const_smul (a n)) =
      fun n => a n • paired ν F hF n := by
  funext n
  apply LinearMap.ext
  intro φ
  rw [paired,paired,LinearMap.smul_apply,pair_apply,pair_apply,← integral_smul]
  exact integral_congr_ae (ae_of_all _ fun _ => smul_comm _ _ _)

theorem paired_sum {ι : Type*} {V : ι → ℕ → G → Hilbert μ} (s : Finset ι)
    (hV : ∀ i, ∀ n, Continuous (V i n)) :
    paired (e := e) ν (fun n g => ∑ i ∈ s, V i n g)
        (fun n => continuous_finsetSum s fun i _ => hV i n) =
      ∑ i ∈ s, paired ν (V i) (hV i) := by
  funext n
  apply LinearMap.ext
  intro φ
  simp only [Finset.sum_apply,LinearMap.sum_apply,paired,pair_apply,Finset.smul_sum]
  exact integral_finsetSum _ (fun i _ => pair_int ν _ (hV i n) φ)

end QINilpotent.PaperI.Areas
