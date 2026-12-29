module

public import QINilpotent.PaperI.AreaHigh.Algebra

/-! High estimates are stable under multiplication by a maximal sequence independent of position. -/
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

variable [MeasurableSpace L] {ρ : Measure L} [IsProbabilityMeasure μ]

theorem maximal_tested {m : ℕ} (r : ∀ n, Regular (F n)) (k : Maximal a)
    (h : Tested (e := e) (Square μ) ρ m (paired ν F (fun n => (r n).continuous))) :
    Tested (e := e) (Square μ) ρ m (paired ν (fun n g => product (a n) (F n g))
      (fun n => ((Regular.fixed (k.poly n).all).product (r n)).continuous)) := by
  intro K hK
  obtain ⟨b,M,hM,hb⟩ := h K hK
  have ha := k.poly
  obtain ⟨U,hU,hu⟩ := k
  refine ⟨b,_,hM.mul hU.abs,fun φ hs hc ht n => ?_⟩
  let z := pair ν (F n) (r n).continuous φ
  have hz : All z := (tested_at h hc).all n
  have hx : All (a n) := (ha n).all
  rw [paired,← (r n).product_pair ν (a n) hx φ]
  filter_upwards [hb φ hs hc ht n,hu n,product_ae hx hz] with ω he hf eq
  change |product (a n) z ω| ≤ _
  rw [eq,abs_mul]
  exact mul_le_mul (hf.trans (le_abs_self _)) he (abs_nonneg _) (abs_nonneg _)

theorem maximal_high (r : ∀ n, Regular (F n)) (k : Maximal a)
    (h : High (e := e) (Square μ) ρ (paired ν F (fun n => (r n).continuous))) :
    High (e := e) (Square μ) ρ (paired ν (fun n g => product (a n) (F n g))
      (fun n => ((Regular.fixed (k.poly n).all).product (r n)).continuous)) := by
  obtain ⟨_,hh⟩ := h
  exact (maximal_tested r k hh).high

omit [IsProbabilityMeasure μ] in
theorem product_sum {ι : Type*} (s : Finset ι) {x : ι → Hilbert μ} {y : Hilbert μ}
    (hx : ∀ i, All (x i)) (hy : All y) :
    product (∑ i ∈ s, x i) y = ∑ i ∈ s, product (x i) y := by
  have h (s : Finset ι) : All (∑ i ∈ s, x i) :=
    (HasMoments.sum s (fun i _ => hx i)).congr (Lp.coeFn_fun_finsetSum s x).symm
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    apply Lp.ext
    filter_upwards [product_ae All.zero hy,Lp.coeFn_zero ℝ 2 μ] with ω hb he
    rw [hb,he,Pi.zero_apply,zero_mul]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj,Finset.sum_insert hj,add_product (hx j) (h s) hy,ih]

end QINilpotent.PaperI.Areas
