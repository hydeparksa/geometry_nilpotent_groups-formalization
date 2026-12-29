module

public import QINilpotent.PaperI.LoopDisplacement.Projection

/-! The projected point of a word of bounded length is a single spatial step with controlled parameter. -/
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

include l π space

theorem projected_step (n : ℕ) {g : A} (hg : g ∈ steps a w) :
    ∃ t : ℝ, |t| ≤ (2^n:ℝ) ∧ r (P (σ.act n g)) = e.exp (t • X) := by
  rcases hg with rfl | hg
  · exact ⟨0,by simp,by rw [map_one (σ.act _),map_one P,map_one r,zero_smul,e.zero]⟩
  obtain ⟨j,t,ht,rfl⟩ := mem_iUnion.mp hg
  change ∃ _, _ ∧ r (P (σ.act n (a.exp (t • w j)))) = _
  rw [l.exp]
  cases j with
  | false => exact ⟨0,by simp,by rw [π.time,map_one,zero_smul,e.zero]⟩
  | true =>
    rw [π.space,space]
    refine ⟨_,?_,rfl⟩
    simp only [travel,Bool.cond_true,zpow_natCast,Real.rpow_one,abs_mul,abs_of_nonneg
      (by positivity : 0 ≤ (2^n:ℝ))]
    exact mul_le_of_le_one_left (by positivity) (abs_le.mpr ht)

theorem projected_word (n : ℕ) {k : ℕ} {g : A} (hg : g ∈ steps a w ^ k) :
    ∃ t : ℝ, |t| ≤ k * (2^n:ℝ) ∧ r (P (σ.act n g)) = e.exp (t • X) := by
  induction k generalizing g with
  | zero =>
    rw [pow_zero,Set.mem_one] at hg
    exact ⟨0,by simp,by rw [hg,map_one (σ.act _),map_one P,map_one r,zero_smul,e.zero]⟩
  | succ k ih =>
    rw [pow_succ] at hg
    obtain ⟨x,hx,y,hy,rfl⟩ := hg
    obtain ⟨s,hs,hx⟩ := ih hx
    obtain ⟨t,ht,hy⟩ := projected_step l π space n hy
    refine ⟨s+t,?_,?_⟩
    · rw [Nat.cast_succ,add_mul,one_mul]
      exact (abs_add_le _ _).trans (add_le_add hs ht)
    rw [map_mul (σ.act _),map_mul P,map_mul r,hx,hy,e.line]

end QINilpotent.PaperI.Loops
