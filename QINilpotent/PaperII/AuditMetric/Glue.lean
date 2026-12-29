module

public import QINilpotent.PaperII.AuditMetric.Arc

/-! Lipschitz curves on consecutive intervals concatenate without increasing the larger Lipschitz constant. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit
open Module MeasureTheory Measure Filter Topology Set Metric NNReal Weak
open scoped ContDiff

variable {L : Type*} [MetricSpace L]

theorem glue {a b d : ℝ} (ab : a ≤ b) (bd : b ≤ d) {f g : ℝ → L} {K J : ℝ≥0}
    (h : LipschitzOnWith K f (Icc a b)) (k : LipschitzOnWith J g (Icc b d)) (e : f b = g b) :
    LipschitzOnWith (max K J) (fun t => if t ≤ b then f t else g t) (Icc a d) := by
  let u (t : ℝ) := if t ≤ b then f t else g t
  have one (t) (ht : t ≤ b) : u t = f t := ite_eq_left ht
  have two (t) (ht : b ≤ t) : u t = g t := by
    rcases ht.eq_or_lt with rfl|gt
    · exact (one b le_rfl).trans e
    · exact ite_eq_right (not_le_of_gt gt)
  have l := (h.weaken (le_max_left K J)).dist_le_mul
  have r := (k.weaken (le_max_right K J)).dist_le_mul
  have step (x : ℝ) (hx : x ∈ Icc a d) (y : ℝ) (hy : y ∈ Icc a d) (le : x ≤ y) :
      dist (u x) (u y) ≤ ((max K J:ℝ≥0):ℝ) * dist x y := by
    rcases le_total b x with xb|xb
    · rw [two _ xb,two _ (xb.trans le)]
      exact r _ ⟨xb,hx.2⟩ _ ⟨xb.trans le,hy.2⟩
    rw [one _ xb]
    rcases le_total y b with yb|yb
    · rw [one _ yb]
      exact l _ ⟨hx.1,xb⟩ _ ⟨hy.1,yb⟩
    rw [two _ yb]
    apply (dist_triangle _ (f b) _).trans
    have d₂ : dist (f b) (g y) ≤ ((max K J:ℝ≥0):ℝ) * dist b y := by
      rw [e]
      exact r b ⟨le_rfl,bd⟩ _ ⟨yb,hy.2⟩
    refine (add_le_add (l x ⟨hx.1,xb⟩ b ⟨ab,le_rfl⟩) d₂).trans_eq ?_
    rw [← mul_add,Real.dist_eq,Real.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr xb),
      abs_of_nonpos (sub_nonpos.mpr yb),abs_of_nonpos (sub_nonpos.mpr le)]
    ring
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rcases le_total x y with q|q
  · exact step x hx y hy q
  rw [dist_comm,dist_comm x y]
  exact step y hy x hx q

end QINilpotent.PaperII.Audit
