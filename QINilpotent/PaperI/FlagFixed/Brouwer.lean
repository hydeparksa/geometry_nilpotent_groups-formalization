module

public import QINilpotent.PaperI.FlagRigidity.Finite
public import QINilpotent.PaperII.Section.Open

/-! The bounded fixed point theorem needed in §6, by the smooth degree argument of Paper II. -/
@[expose] public section
namespace QINilpotent.PaperI.Flag
open Module Set
open Filter Topology Metric MeasureTheory Measure PaperII.Degree
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem fixed_point {f : E → E} (hf : Continuous f) (b : ∀ x, ‖f x‖ ≤ 1) :
    ∃ x, f x = x := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let ν := (addHaar : Measure E)
  by_contra! a
  let χ : ContDiffBump (0 : E) := ⟨3,4,by norm_num,by norm_num⟩
  have n : (0 : E) ∉ (fun x => x - f x) '' tsupport ⇑χ := by
    rintro ⟨x,_,e⟩
    exact a x (sub_eq_zero.mp e).symm
  obtain ⟨δ,pδ,d⟩ := PaperII.Section.clearance χ.hasCompactSupport.isCompact
    (continuous_id.sub hf) n
  let r := min δ 1
  have p : 0 < r := lt_min pδ zero_lt_one
  have l : r ≤ 1 := min_le_right _ _
  obtain ⟨g,bg,dg,_⟩ := hf.exists_contDiff_approx ⊤ continuous_const (fun _ => p)
  obtain ⟨η,k,cη,bη,aη,pη⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (ball_mem_nhds (0 : E) p)
  have one (x : E) (u : ‖x‖ < 3) : ⇑χ =ᶠ[𝓝 x] fun _ => 1 := by
    have m : x ∈ ball (0 : E) 3 := by simpa [mem_ball] using u
    filter_upwards [isOpen_ball.mem_nhds m] with y hy
    exact χ.one_of_mem_closedBall (ball_subset_closedBall hy)
  have small (y : E) (m : y ∈ tsupport η) : ‖y‖ < r := by
    simpa [mem_ball] using k m
  have pos := PaperII.Section.positive ν
    (fun z hz => (one z (by linarith [small z hz])).eq_of_nhds) bη cη
    (fun z => (aη (mem_range_self z)).1) pη
  let F : ℝ × E → E := fun u => u.2 - u.1 • g u.2
  have sm : ContDiff ℝ ∞ F :=
    contDiff_snd.sub (contDiff_fst.smul (bg.comp contDiff_snd))
  have kill : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, fderiv ℝ ⇑χ x ≠ 0 → η (F (t,x)) = 0 := by
    intro t ht x hx
    by_contra w
    have s := small _ (subset_tsupport _ w)
    have h : ‖g x‖ < 2 := by
      have j := dist_triangle (g x) (f x) 0
      rw [dist_zero_right,dist_zero_right] at j
      linarith [b x,dg x]
    have v : ‖t • g x‖ ≤ ‖g x‖ := by
      rw [norm_smul,Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    have u : ‖x‖ < 3 := by
      have j : ‖x‖ ≤ ‖F (t,x)‖ + ‖t • g x‖ := norm_le_norm_sub_add _ _
      linarith
    exact away_derivative (one x u) (subset_tsupport _ hx)
  have e := smooth_homotopy ν χ.contDiff χ.hasCompactSupport bη sm kill
  have q : (fun x => F (0,x)) = id := by ext; simp [F]
  rw [q] at e
  apply pos.ne'
  rw [e,chartIntegral]
  have z (x : E) : χ x * (η (F (1,x)) * (fderiv ℝ (fun y => F (1,y)) x).det) = 0 := by
    by_cases hx : χ x = 0
    · rw [hx,zero_mul]
    suffices η (F (1,x)) = 0 by rw [this,zero_mul,mul_zero]
    by_contra w
    have s := small _ (subset_tsupport _ w)
    have m := d x (subset_tsupport _ hx)
    simp only [F,one_smul,Pi.sub_apply,id_eq,dist_zero_right,← dist_eq_norm] at s m
    linarith [dist_triangle x (g x) (f x),dg x,show r ≤ δ from min_le_left _ _]
  simp only [z,integral_zero]

end QINilpotent.PaperI.Flag
