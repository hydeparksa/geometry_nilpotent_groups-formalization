module

public import QINilpotent.PaperI.AreaAuxiliary.High
public import QINilpotent.PaperI.PowerTravel.Product

/-! A polynomial initial box cost follows directly from additive velocities. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

open Estimates Transfer PaperII.Weak Measure
open PaperII

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ}
    (H : Stratified e δ i c) {σ : DyadicLaw G} {w : Family e μ}
    {X Y : L} {S : Action G (Hilbert μ)}
variable {ι : Type*} [Fintype ι] (v : Basis ι ℝ V) {a : ι → ℝ}
    (l : Letters σ e (fun j => i (v j)) a)
    {f : G → Hilbert μ} {α : ι → Hilbert μ}

variable [IsProbabilityMeasure μ]

omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] in
theorem Letter.linear_cost {a : ℝ} {x : Hilbert μ} (I : Letter e σ S X a)
    (hf : Scaling.Additive S f) (h : Velocity e S X f x) (hx : PolyMoments μ x)
    (n : ℕ) {t : ℝ} (ht : |t| ≤ 1) :
    Bound (fun p => size p x * (2^n:ℝ)^a) (sample σ f n (e.exp (t • X))) := by
  have he := I.profile h n 1 t
  simp only [one_mul,sample,map_one,incoming,hf.one,zero_add] at he
  rw [sample,he,Flow.primitive]
  refine (Bound.interval ((I.flow.continuous x).intervalIntegrable _ _)
    (fun s _ => I.flow.bound s (Bound.of_poly hx))).mono fun p => ?_
  rw [sub_zero,abs_mul,abs_of_pos (by positivity : 0 < (2^n:ℝ)^a),mul_comm _ (size p x)]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) ht) (positive _ _)

include H l in
theorem initial_cost (P : Spatial S) (hs : S.Strong) (hf : Scaling.Additive S f)
    (h : ∀ j, Velocity e S (i (v j)) f (α j)) (hx : ∀ j, PolyMoments μ (α j))
    {u : ℝ} (hu : ∀ j, a j ≤ u) : BoxCost u (sample σ f) := by
  have hk : Allowance (fun p => ∑ j, size p (α j)) :=
    Allowance.sum (K := fun j p => size p (α j)) (fun j _ => ⟨fun _ => positive _ _,(hx j).cost⟩)
  apply Powers.sample_box H v P hf
  refine ⟨_,hk,?_⟩
  intro n g hg
  rcases hg with rfl | hg
  · rw [sample,map_one,hf.one]
    exact Bound.zero.mono fun _ => mul_nonneg (hk.nonneg _) (by positivity)
  obtain ⟨j,t,ht,rfl⟩ := mem_iUnion.mp hg
  refine ((l.letter hs P j).linear_cost hf (h j) (hx j) n (abs_le.mpr ht)).mono fun p => ?_
  exact mul_le_mul (Finset.single_le_sum (f := fun k => size p (α k))
    (fun _ _ => positive _ _) (Finset.mem_univ j))
    (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (hu j))
    (by positivity) (hk.nonneg p)

end QINilpotent.PaperI.Areas
