module

public import QINilpotent.PaperII.Energy.Caccioppoli

/-! Smooth scalar cut-offs with prescribed inner and outer balls.
The norm on the model space need not be smooth. -/
@[expose] public section
namespace QINilpotent.PaperII.Energy
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Degree
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [FiniteDimensional ℝ L] {F : G → G}
    {B : G ≃ G} {K J : ℝ≥0} {r s : ℝ}
    [LocallyCompactSpace G]

open Weak

structure Cut (e : ExpChart G L) (r s : ℝ) (φ : Kernel e) : Prop where
  range : ∀ x, φ.val x ∈ Icc (0 : ℝ) 1
  one : ∀ x ∈ ball (1 : G) r, φ.val =ᶠ[𝓝 x] fun _ => 1
  support : tsupport φ.val ⊆ ball (1 : G) s

omit [IsTopologicalGroup G] [LocallyCompactSpace G] in
theorem smooth_support (e : ExpChart G L) {U : Set G} (h : IsOpen U) :
    ∃ f : G → ℝ, Function.support f = U ∧ smooth e f ∧ ∀ x, 0 ≤ f x := by
  obtain ⟨f,supp,c,b⟩ :=
    (h.preimage e.exp.continuous).exists_contDiff_support_eq (n := ⊤)
  refine ⟨f ∘ e.exp.symm,?_,?_,fun x => (b (mem_range_self _)).1⟩
  · ext x
    change e.exp.symm x ∈ Function.support f ↔ _
    rw [supp,mem_preimage,e.exp.apply_symm_apply]
  · simpa only [smooth,Function.comp_def,e.exp.symm_apply_apply] using! c

omit [IsTopologicalGroup G] in
include D in
theorem cut_exists (h : r < s) : ∃ φ : Kernel e, Cut e r s φ := by
  obtain ⟨u,hu,hu'⟩ := exists_between h
  obtain ⟨f,sf,cf,pf⟩ := smooth_support e (isOpen_ball (x := (1 : G)) (ε := u))
  obtain ⟨g,sg,cg,pg⟩ := smooth_support e
    (isClosed_closedBall (x := (1 : G)) (ε := r)).isOpen_compl
  have pos (x : G) : 0 < f x + g x := by
    by_cases h : x ∈ closedBall (1 : G) r
    · have a : x ∈ Function.support f := by rw [sf]; exact closedBall_subset_ball hu h
      exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne (pf x) (Ne.symm a)) (pg x)
    · have a : x ∈ Function.support g := by rw [sg]; exact h
      exact add_pos_of_nonneg_of_pos (pf x) (lt_of_le_of_ne (pg x) (Ne.symm a))
  let p := fun x => f x / (f x + g x)
  have sm : smooth e p := ContDiff.div cf (ContDiff.add cf cg) (fun x => (pos _).ne')
  have sub : tsupport p ⊆ closedBall (1 : G) u := by
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    apply ball_subset_closedBall
    rw [← sf]
    intro hz
    exact hx (by simp [p,hz])
  have cp := (compact_ball_one D u).of_isClosed_subset (isClosed_tsupport p) sub
  refine ⟨⟨p,sm,cp,subset_univ _⟩,fun x => ⟨div_nonneg (pf _) (pos _).le,
    (div_le_one (pos _)).mpr (le_add_of_nonneg_right (pg _))⟩,?_,
    sub.trans (closedBall_subset_ball hu')⟩
  intro x hx
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy
  have z : g y = 0 := by
    by_contra hn
    have m : y ∈ Function.support g := hn
    rw [sg] at m
    exact m (ball_subset_closedBall hy)
  have hpos := pos y
  change p y = 1
  simp only [p,z,add_zero] at hpos ⊢
  exact div_self hpos.ne'

end QINilpotent.PaperII.Energy
