module

public import QINilpotent.PaperI.AuditDrift.Approx

/-! The high estimate and the two-box cost are stable under replacement of the drift increment by a continuous representative up to the allowed error. -/
@[expose] public section
namespace QINilpotent.PaperI.Returns
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

open Scaling Measure Estimates Transfer
open PaperII (Dilations Stratified)
open Areas (Bound BoxCost sample sample_cont paired shifted shifted_cont atHeight atHeight_apply)

variable {G L V ι : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {σ : DyadicLaw G} {w : ι → L} {a : ι → ℝ}
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Action G (Hilbert μ)} {x y : Hilbert μ} {f : G → Hilbert μ}
    {s : ℝ} {α : ι → Hilbert μ}

variable [IsTopologicalGroup G] {F : G → Hilbert μ} {b : ℝ}

omit [IsTopologicalGroup G] in
theorem old_approx (d : BoxCost s (sample σ (F-f))) (old : BoxCost b (sample σ f))
    (le : s ≤ b) : BoxCost b (sample σ F) := by
  intro B hB
  apply (((d B hB).raise le).add (old B hB)).congr
  intro n g _
  simp only [sample,Pi.sub_apply,sub_add_cancel]

theorem defect_approx (P : Spatial S)
    (d : BoxCost s (sample σ (F-f))) (err : DefectCost σ S f s) :
    DefectCost σ S F s := by
  intro B hB
  have t := (d _ (hB.image (continuous_fst.mul continuous_snd))).comp (D := B)
    (i := fun _ p => p.1 * p.2) (fun _ _ hp => mem_image_of_mem _ hp)
  have x := (d _ (hB.image continuous_fst)).comp (D := B)
    (i := fun _ p => p.1) (fun _ _ hp => mem_image_of_mem _ hp)
  have y := (d _ (hB.image continuous_snd)).comp (D := B)
    (i := fun _ p => p.2) (fun _ _ hp => mem_image_of_mem _ hp)
  apply ((err B hB).add ((t.sub x).sub (y.shift P (fun n p => σ.act n p.1)))).congr
  intro n p _
  simp only [sample,defect,Pi.sub_apply,map_mul,map_sub]
  abel

omit [IsTopologicalGroup G] in
theorem error_line (l : Letters σ e w a) (j : ι) (x : Hilbert μ)
    (d : BoxCost s (sample σ (F-f)))
    {K : ℝ≥0∞ → ℝ} (k : Allowance K)
    (z : ∀ n : ℕ, ∀ t : ℝ, |t| ≤ (2^n : ℝ)^a j →
      Bound (fun p => K p * (2^n : ℝ)^s) (F (e.exp (t • w j)) - t • x)) :
    ∃ J : ℝ≥0∞ → ℝ, Allowance J ∧ ∀ n : ℕ, ∀ t : ℝ, |t| ≤ (2^n : ℝ)^a j →
      Bound (fun p => J p * (2^n : ℝ)^s) (f (e.exp (t • w j)) - t • x) := by
  obtain ⟨J,hJ,h⟩ := line_box (F := fun _ => F-f) l j 1 d
  refine ⟨_,k.add hJ,fun n t ht => ?_⟩
  have b := (z n t ht).sub (h n t (by rwa [one_mul]))
  rw [Pi.sub_apply,sub_sub_sub_cancel_left] at b
  exact b.mono fun _ => by rw [add_mul]

end QINilpotent.PaperI.Returns
