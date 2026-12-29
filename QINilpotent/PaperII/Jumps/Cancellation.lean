module

public import QINilpotent.PaperII.Jumps.Ends

/-! Cancellation on one line at any non-zero level with finitely
many transverse crossings. Only the signed density of each window
enters the sum. -/
@[expose] public section
namespace QINilpotent.PaperII.Jumps
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible Fibres Counts Crossing Swept

variable {G L V : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {P : Horizontal e D V} {F : G → G} {f : G → ℝ} {S : Set G}
    {v : V} {x y : G} {r s t a d : ℝ} {k l C : ℝ≥0}
variable [MeasurableSpace G] [BorelSpace G] {μ : Measure G} {ρ : G → ℝ}
    {U W A B : Set G} {w : G} {τ : G → ℝ}
variable {ι : Type*} {E : ι → Event P v F f w t μ ρ} {I : Finset ι} {j : ι}
variable [FiniteDimensional ℝ L] [IsIsometricSMul G G]
variable [LocallyCompactSpace G] [IsFiniteMeasureOnCompacts μ] [IsOpenPosMeasure μ]

omit [Group G] [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] in
theorem side_compact (t : ℝ) (k : HasCompactSupport f) : IsCompact (closure (side f t)) := by
  apply k.isCompact.of_isClosed_subset isClosed_closure
  refine closure_minimal ?_ (isClosed_tsupport f)
  intro x m
  apply subset_tsupport
  intro z
  change 0 < t * (f x-t) at m
  rw [z] at m
  nlinarith [sq_nonneg t]

omit [Group G] [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] in
theorem boundary (n : t ≠ 0) (b : Continuous f) (h : x ∈ frontier (side f t)) :
    f x = t := by
  have g : 0 = t * (f x-t) := frontier_lt_subset_eq continuous_const
    (continuous_const.mul (b.sub continuous_const)) h
  exact sub_eq_zero.mp ((mul_eq_zero.mp g.symm).resolve_left n)

theorem cancellation (c : Coordinate P v τ) (u : Continuous F)
    (b : Continuous f) (k : HasCompactSupport f) (n : t ≠ 0)
    (l : LocallyIntegrable ρ μ) (z : Local μ F ρ)
    (inj : Function.Injective fun i => (E i).x)
    (all : ∀ x r, F x = path P w v r → f x = t → ∃ j ∈ I, (E j).s = r ∧ x = (E j).x) :
    ∑ j ∈ I, sign (E j).d * (E j).a = 0 := by
  have o : IsOpen (side f t) := isOpen_lt continuous_const
    (continuous_const.mul (b.sub continuous_const))
  have cp := side_compact t k
  have g (s : ℝ) : Covers E I s (side f t) :=
    ⟨fun x m p => all x s p (boundary n b m),fun _ _ _ => Eventually.of_forall fun _ => Iff.rfl⟩
  let S := fun r a => Stable μ F ρ (side f t) (path P w v r) (a + ∑ j ∈ I, (E j).step r)
  obtain ⟨a,h⟩ := connected (S := S) (fun s => (g s).adjust inj u b l z o cp)
    (fun _ _ _ p q => add_right_cancel (Stable.unique p q))
  obtain ⟨r,s,e,p,q,m,d⟩ := endpoints c u cp h
  have eq := add_left_cancel ((p.unique q).trans (m.unique d).symm)
  apply (mul_eq_zero.mp (show sign t * (∑ j ∈ I, sign (E j).d * (E j).a) = 0 from ?_)).resolve_left
    (mt Crossing.sign_zero.mp n)
  rw [Finset.mul_sum,← sub_eq_zero.mpr eq,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j hj => ((E j).difference (e j hj).1 (e j hj).2).symm

end QINilpotent.PaperII.Jumps
