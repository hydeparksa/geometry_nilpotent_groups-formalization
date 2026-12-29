module

public import QINilpotent.PaperI.LoopDisplacement.Increment
public import QINilpotent.PaperI.LoopDisplacement.Power

/-! The difference between a word and its projection has the displacement power uniformly on compact sets. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
variable {A W : Type*} [Group A] [MetricSpace A]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {a : ExpChart A W}
    {w : Bool → W} {σ : DyadicLaw A} {b : ℝ} {P : A →* A}
variable {G L : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {X Y : L} {r : A →* G}
    (l : Letters σ a w (travel b)) (π : Projection a w P)
    (space : ∀ t : ℝ, r (a.exp (t • w true)) = e.exp (t • X))
    (time : ∀ t : ℝ, r (a.exp (t • w false)) = e.exp (t • Y))
variable [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    {n : ℕ} (C : CentralFiltration e n)
    {N : Submodule ℝ L} {J : Subgroup G} (m : e.matches J N)
    (hX : X ∈ N) (hY : Y ∈ derived e N)
    {q : G → ℝ≥0∞ → ℝ} (len : Length J q)
    {u d : ℝ} (rel : Relative e X Y b d) (hd : 0 ≤ d)
    (hu : 0 ≤ u) (h : PowerOn J q u)
    (into : ∀ g, r g ∈ J)

include l π space time C m hX hY len rel hd hu h into
theorem displacement_cost (k : ℕ) :
    ∃ B : ℝ≥0∞ → ℝ, Allowance B ∧ ∀ n : ℕ, ∀ g ∈ steps a w ^ k,
      ∀ p : ℝ≥0∞, 2 ≤ p → p ≠ ∞ → q (displacement P r σ n g) p ≤ B p * (2^n:ℝ)^(d*u) := by
  induction k with
  | zero =>
    refine ⟨_,.const 0 le_rfl,fun n g hg p hp ht => ?_⟩
    rw [pow_zero,Set.mem_one] at hg
    simp [hg,displacement,len.one p hp ht]
  | succ k ih =>
    obtain ⟨B,hB,hb⟩ := ih
    obtain ⟨K,hK,hk⟩ := conjugate_power C m hX hY rel hd hu h k
    refine ⟨_,hK.add hB,fun n g hg p hp ht => ?_⟩
    rw [pow_succ'] at hg
    obtain ⟨x,hx,y,hy,rfl⟩ := hg
    obtain ⟨s,t,hs,ht',he⟩ := displacement_step l π space time n hx hy
    have mem (g : A) : displacement P r σ n g ∈ J := J.mul_mem (J.inv_mem (into _)) (into _)
    have hm : e.exp (s • X) * e.exp (t • Y) * (e.exp (s • X))⁻¹ ∈ J := by
      rw [eq_mul_inv_iff_mul_eq.mpr he.symm]
      exact J.mul_mem (mem _) (J.inv_mem (mem _))
    rw [he,add_mul]
    exact (len.mul hm (mem y) p hp ht).trans (add_le_add
      (hk _ _ _ (one_le_pow₀ (by norm_num)) hs ht' p hp ht) (hb _ _ hy p hp ht))

end QINilpotent.PaperI.Loops
