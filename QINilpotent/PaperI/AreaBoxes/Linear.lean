module

public import QINilpotent.PaperI.AreaBoxes.Triangle

/-! Sums and scalar separation for maximal box estimates. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

open Estimates Transfer PaperII.Weak Measure

variable {G : Type*} [MetricSpace G] [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsFiniteMeasureOnCompacts ν] {B : Set G} {f g : G → Hilbert μ}
    {F U : ℕ → G → Hilbert μ}

variable {x : Hilbert μ} {a : ℕ → Hilbert μ}

theorem product_sq_smul (hx : All x) (c : ℝ) :
    product (c • x) (c • x) = c^2 • product x x := by
  rw [product_smul (hx.smul c) hx,product_comm _ x,product_smul hx hx,smul_smul,pow_two]

omit [MetricSpace G] [BorelSpace G] [IsFiniteMeasureOnCompacts ν] in
theorem boxRoot_smul (c : G → ℝ) (hx : All x) :
    boxRoot ν B (fun g => c g • x) =ᵐ[μ]
      fun ω => Real.sqrt (∫ g in B, (c g)^2 ∂ν) * |x ω| := by
  let r := ∫ g in B, (c g)^2 ∂ν
  have hr : 0 ≤ r := integral_nonneg fun _ => sq_nonneg _
  filter_upwards [Lp.coeFn_smul r (product x x),product_ae hx hx] with ω hs hp
  simp only [boxRoot,product_sq_smul hx,integral_smul_const]
  change Real.sqrt ((r • product x x : Hilbert μ) ω) = _
  rw [hs,Pi.smul_apply,smul_eq_mul,hp,Real.sqrt_mul hr,← pow_two,Real.sqrt_sq_eq_abs]

omit [BorelSpace G] [IsFiniteMeasureOnCompacts ν] in
theorem MaximalBoxes.smul (c : G → ℝ) (h : Maximal a) :
    MaximalBoxes ν (fun n g => c g • a n) := by
  intro B _
  have hx := h.poly
  obtain ⟨U,hU,b⟩ := h
  refine ⟨_,hU.scale (Real.sqrt (∫ g in B, (c g)^2 ∂ν)),fun n => ?_⟩
  filter_upwards [boxRoot_smul (ν := ν) (B := B) c (show All (a n) from (hx n).all),b n]
    with ω eq hb
  rw [eq]
  exact mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)

variable [IsProbabilityMeasure μ]

theorem MaximalBoxes.add (h : MaximalBoxes ν F) (k : MaximalBoxes ν U)
    (hF : ∀ n, Regular (F n)) (hU : ∀ n, Regular (U n)) :
    MaximalBoxes ν (fun n g => F n g + U n g) := by
  intro B hB
  obtain ⟨A,hA,b⟩ := h B hB
  obtain ⟨C,hC,d⟩ := k B hB
  refine ⟨_,hA.add hC,fun n => ?_⟩
  filter_upwards [box_triangle (ν := ν) hB (hF n) (hU n) ((hF n).add (hU n))
    (fun _ _ => abs_add_le _ _),b n,d n] with ω he hb hd
  exact he.trans (add_le_add hb hd)

theorem MaximalBoxes.sum {ι : Type*} {V : ι → ℕ → G → Hilbert μ} (s : Finset ι)
    (h : ∀ i ∈ s, MaximalBoxes ν (V i)) (r : ∀ i ∈ s, ∀ n, Regular (V i n)) :
    MaximalBoxes ν (fun n g => ∑ i ∈ s, V i n g) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hh := MaximalBoxes.smul (ν := ν) (fun _ => (0 : ℝ)) (Squares.zero (μ := μ)).maximal
    simpa using hh
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    have rs := fun i hi => r i (Finset.mem_insert_of_mem hi)
    exact (h j (Finset.mem_insert_self _ _)).add (ih (fun _ hi =>
      h _ (Finset.mem_insert_of_mem hi)) rs) (r j (Finset.mem_insert_self _ _))
        (fun n => Regular.sum s (fun i hi => rs i hi n))

end QINilpotent.PaperI.Areas
