module

public import QINilpotent.PaperI.LoopDefect.Paths

/-! Taking bounded word paths extends the half-arm bounds to every compact box. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers

variable {Ω G L : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {σ : DyadicLaw G} {d r : ℝ} {f : G → Hilbert μ}
    (P : Spatial S) (h1 : f 1 = 0) (err : Returns.DefectCost σ S f r) (hr : r ≤ d)

variable [IsTopologicalGroup G] {τ : Type*} [Fintype τ] {w : τ → L}

def HalfArms (σ : DyadicLaw G) (e : ExpChart G L) (w : τ → L) (d : ℝ)
    (f : G → Hilbert μ) :=
  ∀ j, CostOn (Icc (0:ℝ) 1) d (fun n t => sample σ f n (e.exp (t • w j)))

include P h1 err hr

theorem steps_cost (h : HalfArms σ e w d f) :
    CostOn (steps e w) d (sample σ f) := by
  choose J hJ c using fun j => inverse_cost P h1 err hr (w j) (h j)
  choose K hK b using h
  have hh : Allowance (fun p => ∑ j, (K j p + J j p)) :=
    Allowance.sum (fun j _ => (hK j).add (hJ j))
  refine ⟨_,hh,fun n x hx => ?_⟩
  rcases hx with rfl | hx
  · rw [sample,map_one,h1]
    exact Bound.zero.mono fun p => mul_nonneg (hh.nonneg _) (by positivity)
  obtain ⟨j,t,ht,rfl⟩ := mem_iUnion.mp hx
  have he (p) : K j p + J j p ≤ ∑ i, (K i p + J i p) :=
    Finset.single_le_sum (f := fun i => K i p + J i p)
      (fun i _ => add_nonneg ((hK i).nonneg p) ((hJ i).nonneg p)) (Finset.mem_univ _)
  rcases le_total 0 t with hp|hp
  · exact (b j n t ⟨hp,ht.2⟩).mono fun p => mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_right ((hJ j).nonneg p)).trans (he p)) (by positivity)
  have hc := c j n (-t) ⟨neg_nonneg.mpr hp,neg_le.mp ht.1⟩
  dsimp only at hc
  rw [neg_neg] at hc
  exact hc.mono fun p => mul_le_mul_of_nonneg_right
    ((le_add_of_nonneg_left ((hK j).nonneg p)).trans (he p)) (by positivity)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ L] {i : V →ₗ[ℝ] L} {δ : Dilations G} {k : ℕ}
    (H : Stratified e δ i k) (v : Basis τ ℝ V)

include H in
theorem old_bound (h : HalfArms σ e (fun j => i (v j)) d f) : BoxCost d (sample σ f) := by
  let K := steps e (fun j => i (v j))
  have base := steps_cost P h1 err hr h
  have bound (n : ℕ) : IsCompact (K^n) ∧ CostOn (K^n) d (sample σ f) := by
    induction n with
    | zero =>
      rw [pow_zero]
      refine ⟨isCompact_singleton,CostOn.zero.congr fun _ x hx => ?_⟩
      rw [sample,show x = 1 from hx,map_one,h1]
    | succ n ih =>
      rw [pow_succ]
      exact ⟨ih.1.mul compact_steps,product_cost P err hr ih.1 compact_steps ih.2 base⟩
  intro B hB
  obtain ⟨n,hn⟩ := steps_compact_box H v hB
  obtain ⟨I,hI,b⟩ := (bound n).2
  exact ⟨_,hI,fun m x hx => b m x (hn hx)⟩

end QINilpotent.PaperI.Loops
