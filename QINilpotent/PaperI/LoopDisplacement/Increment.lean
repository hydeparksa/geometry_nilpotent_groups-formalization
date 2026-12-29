module

public import QINilpotent.PaperI.LoopDisplacement.Prefix

/-! A prepended letter changes the relative displacement by conjugating a bounded time step by the projection of the old word. -/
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

noncomputable def displacement (P : A →* A) (r : A →* G) (σ : DyadicLaw A) (n : ℕ) (g : A) :=
  (r (P (σ.act n g)))⁻¹ * r (σ.act n g)

include l π space time in
theorem displacement_step (n : ℕ) {k : ℕ} {x y : A}
    (hx : x ∈ steps a w) (hy : y ∈ steps a w ^ k) :
    ∃ s t : ℝ, |s| ≤ k * (2^n:ℝ) ∧ |t| ≤ (2^n:ℝ)^b ∧
      displacement P r σ n (x*y) =
        e.exp (s • X) * e.exp (t • Y) * (e.exp (s • X))⁻¹ * displacement P r σ n y := by
  obtain ⟨s,hs,eq⟩ := projected_word l π space n hy
  have hh : ∃ t : ℝ, |t| ≤ (2^n:ℝ)^b ∧
      (r (P (σ.act n x)))⁻¹ * r (σ.act n x) = e.exp (t • Y) := by
    rcases hx with rfl | hx
    · exact ⟨0,by rw [abs_zero]; positivity,by simp [e.zero]⟩
    obtain ⟨j,t,ht,rfl⟩ := mem_iUnion.mp hx
    simp only [l.exp]
    cases j with
    | true => exact ⟨0,by rw [abs_zero]; positivity,by rw [π.space,inv_mul_cancel,zero_smul,e.zero]⟩
    | false =>
      rw [π.time,map_one,inv_one,one_mul,time]
      refine ⟨_,?_,rfl⟩
      simp only [travel,Bool.cond_false,zpow_natCast,abs_mul,abs_of_nonneg
        (by positivity : 0 ≤ (2^n:ℝ)^b)]
      exact mul_le_of_le_one_left (by positivity) (abs_le.mpr ht)
  obtain ⟨t,ht,eq'⟩ := hh
  refine ⟨-s,t,by rw [abs_neg]; exact hs,ht,?_⟩
  rw [displacement,displacement,map_mul (σ.act _),map_mul P,map_mul r,map_mul r,
    neg_smul,e.neg,← eq,← eq']
  group

end QINilpotent.PaperI.Loops
