module

public import QINilpotent.PaperII.Jumps.Adjustment

/-! A value valid near every time, with the time itself possibly
removed, is independent of the time. For a relatively compact
source the unadjusted count vanishes at both ends of a line. -/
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

theorem connected {S : ℝ → ℝ → Prop}
    (h : ∀ s, ∃ a : ℝ, ∀ᶠ r in 𝓝[≠] (s:ℝ), S r a)
    (u : ∀ r a b, S r a → S r b → a = b) :
    ∃ a, ∀ s, ∀ᶠ r in 𝓝[≠] (s:ℝ), S r a := by
  choose a ha using h
  have t : IsLocallyConstant a := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun s => ?_
    filter_upwards [(eventually_nhdsWithin_iff.mp (ha s)).eventually_nhds] with z hz
    by_cases v : z = s
    · rw [v]
    have w : ∀ᶠ r in 𝓝 z, S r (a s) := by
      filter_upwards [hz,eventually_ne_nhds v] with r m e using m e
    obtain ⟨r,b,c⟩ := ((ha z).and (w.filter_mono nhdsWithin_le_nhds)).exists
    exact u _ _ _ b c
  exact ⟨a 0,fun s => t.apply_eq_of_preconnectedSpace s 0 ▸ ha s⟩

omit [BorelSpace G] in
theorem Event.difference (q : Event P v F f w t μ ρ) (hr : q.s < r) (hs : s < q.s) :
    q.step r - q.step s = sign t * (sign q.d * q.a) := by
  have z : 0 < r-q.s := sub_pos.mpr hr
  have y : s-q.s < 0 := sub_neg.mpr hs
  have e : sign (t*q.d) = sign t * sign q.d := by rw [sign,sign,sign,abs_mul,div_mul_div_comm]
  rw [← mul_assoc,← e,Event.step,Event.step,← mul_assoc,← mul_assoc]
  rcases lt_trichotomy (t*q.d) 0 with p|p|p
  · simp [Crossing.sign_neg p,(mul_neg_of_neg_of_pos p z).not_gt,mul_pos_of_neg_of_neg p y]
  · simp [p,sign]
  simp [Crossing.sign_pos p,mul_pos p z,(mul_neg_of_pos_of_neg p y).not_gt]

theorem endpoints (c : Coordinate P v τ) (u : Continuous F)
    (k : IsCompact (closure A))
    (h : ∀ s, ∀ᶠ r in 𝓝[≠] (s:ℝ),
      Stable μ F ρ A (path P w v r) (a + ∑ j ∈ I, (E j).step r)) :
    ∃ r s : ℝ, (∀ j ∈ I, (E j).s < r ∧ s < (E j).s) ∧
      Stable μ F ρ A (path P w v r) (a + ∑ j ∈ I, (E j).step r) ∧
      Stable μ F ρ A (path P w v r) 0 ∧
      Stable μ F ρ A (path P w v s) (a + ∑ j ∈ I, (E j).step s) ∧
      Stable μ F ρ A (path P w v s) 0 := by
  let T := (fun j => (E j).s) '' (I : Set ι) ∪
    (fun y => τ y - τ w) '' (F '' closure A)
  have cp : IsCompact T := (I.finite_toSet.image _).isCompact.union
    ((k.image u).image (c.cont.sub continuous_const))
  obtain ⟨R,b⟩ := cp.bddAbove
  obtain ⟨L,l⟩ := cp.bddBelow
  obtain ⟨r,p,q⟩ := ((h (R+1)).and (mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (show R < R+1 by linarith)))).exists
  obtain ⟨s,m,n⟩ := ((h (L-1)).and (mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show L-1 < L by linarith)))).exists
  have g (a) (ta : path P w v a ∈ F '' closure A) : a ∈ T :=
    Or.inr ⟨_,ta,by simp only [c.along,add_sub_cancel_left]⟩
  refine ⟨r,s,?_,p,Stable.empty μ ρ u k (fun v => (not_le.mpr q) (b (g _ v))),
    m,Stable.empty μ ρ u k (fun v => (not_le.mpr n) (l (g _ v)))⟩
  intro j hj
  have t : (E j).s ∈ T := Or.inl ⟨j,hj,rfl⟩
  exact ⟨lt_of_le_of_lt (b t) q,lt_of_lt_of_le n (l t)⟩

end QINilpotent.PaperII.Jumps
