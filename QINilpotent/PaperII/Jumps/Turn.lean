module

public import QINilpotent.PaperII.Jumps.Event

/-! The one-centre estimate forces every nearby preimage in the
window into a prescribed neighbourhood. The strict sign inequality
then persists on a target neighbourhood of each nearby line point. -/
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
variable [IsIsometricSMul G G] (q : Event P v F f w t μ ρ)

theorem same_side {a b t : ℝ} (p : 0 < a*b) : 0 < t*a ↔ 0 < t*b := by
  rcases mul_pos_iff.mp p with ⟨u,v⟩ | ⟨u,v⟩
  · rw [mul_pos_iff_of_pos_right u,mul_pos_iff_of_pos_right v]
  simp [mul_pos_iff,u,v,u.not_gt,v.not_gt]

omit [BorelSpace G] in
theorem Event.passage (u : Continuous F) (b : Continuous f) (o : IsOpen B)
    (m : q.x ∈ B) :
    ∀ᶠ r in 𝓝[≠] q.s, path P w v r ∈ q.W ∧
      ∀ᶠ z in 𝓝 (path P w v r), ∀ x ∈ q.U, F x = z →
        x ∈ B ∧ (x ∈ side f t ↔ 0 < t * (q.d * (r-q.s))) := by
  obtain ⟨δ,p,h⟩ := q.trace.turn q.nonzero
  obtain ⟨_,l⟩ := path_lip P w v
  have n : path P w v q.s ∈ q.W := q.place ▸ q.fits.target
  have j := neighbourhood u q.window n o
    (fun x mx eq => (Crossing.unique q.fits mx (eq.trans q.place.symm)).symm ▸ m)
  have a : Tendsto (path P w v) (𝓝[≠] q.s) (𝓝 (path P w v q.s)) :=
    l.continuous.continuousAt.mono_left nhdsWithin_le_nhds
  filter_upwards [a.eventually j,a (q.window.target.mem_nhds n),
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ p),self_mem_nhdsWithin] with r d y hr nr
  have k : |r-q.s| < δ := by simpa only [Metric.mem_ball,Real.dist_eq] using hr
  let C := {x | 0 < (f x-t) * (q.d*(r-q.s))}
  have op : IsOpen C := isOpen_lt continuous_const ((b.sub continuous_const).mul continuous_const)
  have g : ∀ x ∈ q.U, F x = path P w v r → x ∈ C := by
    intro x hx z
    have e : F x = path P (F q.x) v (r-q.s) := by
      rw [q.place,line_add,add_sub_cancel,z]
    simpa only [q.level] using! h _ (sub_ne_zero.mpr nr) k _ hx e
  refine ⟨y,?_⟩
  filter_upwards [neighbourhood u q.window y (o.inter op) (fun x hx z =>
    ⟨d x hx z,g x hx z⟩)] with z hz x hx e
  exact ⟨(hz x hx e).1,same_side (hz x hx e).2⟩

theorem Event.restore (u : Continuous F) (b : Continuous f) (l : LocallyIntegrable ρ μ)
    (oa : IsOpen A) (ka : IsCompact (closure A)) (o : IsOpen B)
    (m : q.x ∈ B) (sub : closure B ⊆ q.U) (agree : ∀ x ∈ B, x ∈ A ↔ x ∈ side f t) :
    ∀ᶠ r in 𝓝[≠] q.s, ∀ a, Stable μ F ρ (A \ closure B) (path P w v r) a →
      Stable μ F ρ A (path P w v r) (a + q.step r) := by
  filter_upwards [q.passage u b o m] with r h a ha
  refine ha.trim q.count q.window u l oa ka sub h.1 _ ?_
  filter_upwards [h.2] with z hz x hx e
  obtain ⟨mb,eq⟩ := hz x hx e
  exact ⟨mb,(agree x mb).trans eq⟩

end QINilpotent.PaperII.Jumps
