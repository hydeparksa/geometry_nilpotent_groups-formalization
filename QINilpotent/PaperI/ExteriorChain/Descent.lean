module

public import QINilpotent.PaperI.OrderedTorsion.Commute
public import QINilpotent.PaperI.EstimatePerturb.Theorem

/-! Successive exterior derivatives. A shift in either index uses
one derivative, and only the terminal row survives after enough shifts. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Exterior
open Scaling Areas
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [MeasurableSpace L] [BorelSpace L] {ν : Measure L} [IsAddHaarMeasure ν]
    (H : Stratified e δ i c)
    {X Y : L} {u : Family e μ}

variable {k N : ℕ}
    (T : ℕ → ℕ → Family e μ)
    (step : ∀ h < k, ∀ j < N, High (Square μ) ν
      (D (stratifiedLaw H) X (T h j) - T h (j+1) + T (h+1) j))
    (stop : ∀ h, T h N = 0)

include step stop in
theorem descend (h : ℕ) (hh : h ≤ k) (j : ℕ) (hj : j ≤ N) :
    ∃ a : ℕ → ℝ, High (Square μ) ν
      ((D (stratifiedLaw H) X ^ (k+N-h-j)) (T h j) -
       ∑ l ∈ Finset.range N, a l • (D (stratifiedLaw H) X ^ (N-l)) (T k l)) := by
  let B := D (stratifiedLaw H) X (μ := μ)
  let v (l : ℕ) := (B ^ (N-l)) (T k l)
  have last : ∀ t, ∃ a : ℕ → ℝ, High (Square μ) ν
      ((B ^ (k+N-t-N)) (T t N) - ∑ l ∈ Finset.range N, a l • v l) := by
    intro t
    refine ⟨0,?_⟩
    simp only [stop,map_zero,Pi.zero_apply,zero_smul,Finset.sum_const_zero,sub_zero]
    exact .zero (squareCosts μ) ν
  induction hj using Nat.decreasingInduction generalizing h with
  | self => exact last _
  | of_succ j hj right =>
    induction hh using Nat.decreasingInduction with
    | self =>
      refine ⟨fun l => if l=j then 1 else 0,?_⟩
      rw [show k+N-k-j=N-j by omega,Finset.sum_eq_single_of_mem j
        (Finset.mem_range.mpr hj) (fun l _ hl => by simp [hl])]
      simp
      exact .zero (squareCosts μ) ν
    | of_succ h hh down =>
      obtain ⟨a,ha⟩ := right h (by omega)
      obtain ⟨b,hb⟩ := down
      refine ⟨a-b,?_⟩
      have st := (step h hh j hj).power_D (squareCosts μ) H X (k+N-h-j-1)
      have join := st.add (squareCosts μ) (ha.sub (squareCosts μ) hb)
      rw [map_add,map_sub,← mul_apply_eq_comp,← pow_succ,
        show k+N-h-j-1+1=k+N-h-j by omega] at join
      rw [show k+N-h-(j+1)=k+N-h-j-1 by omega,
        show k+N-(h+1)-j=k+N-h-j-1 by omega] at join
      simp only [Pi.sub_apply]
      rw [show (∑ l ∈ Finset.range N, (a l - b l) • ((D (stratifiedLaw H) X) ^ (N-l)) (T k l)) =
          (∑ l ∈ Finset.range N, a l • ((D (stratifiedLaw H) X) ^ (N-l)) (T k l)) -
          ∑ l ∈ Finset.range N, b l • ((D (stratifiedLaw H) X) ^ (N-l)) (T k l) by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro l _
        exact _root_.sub_smul (a l) (b l) (((D (stratifiedLaw H) X) ^ (N-l)) (T k l))]
      convert join using 1
      abel

end Exterior

end QINilpotent.PaperI
