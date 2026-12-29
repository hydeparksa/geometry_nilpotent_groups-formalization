module

public import QINilpotent.PaperI.CurveLift.Increment

/-! Appending the last time preserves the same Lipschitz bound on the whole sample. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Filter Topology
open scoped NNReal ContDiff Pointwise

variable {G : Type*} [Group G] [MetricSpace G] {D : Dilations G} {K J : ℝ≥0}
variable {L V : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} (P : Horizontal e D V)
variable [IsIsometricSMul G G] {C : ℝ≥0}
    (hC : ∀ v, dist 1 (P.lift v) ≤ C * ‖v‖) {u : ℝ → V} (hu : LipschitzWith K u)

include hC hu

theorem sample_lift (S : Finset ℝ) :
    ∃ f : ℝ → G, (∀ t ∈ S, P.p (f t) = u t) ∧
      ∀ s ∈ S, ∀ t ∈ S, dist (f s) (f t) ≤ ↑(C*K) * dist s t := by
  induction S using Finset.induction_on_max with
  | empty => exact ⟨fun _ => 1,by simp,by simp⟩
  | insert a S ha ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · subst S
      refine ⟨fun _ => P.lift (u a),?_,?_⟩
      · simpa [Horizontal.lift] using P.proj (u a)
      · simp
    obtain ⟨f,hf,hL⟩ := ih
    let b := S.max' h
    have hb : b ∈ S := S.max'_mem h
    let g (t : ℝ) := if t = a then f b * P.lift (u a - u b) else f t
    have old (t : ℝ) (ht : t ∈ S) : g t = f t := ite_eq_right (ha t ht).ne
    have ga : g a = f b * P.lift (u a - u b) := ite_eq_left rfl
    have last (s : ℝ) (hs : s ∈ S) :
        dist (g s) (g a) ≤ ↑(C*K) * dist s a := by
      have step : dist (f b) (g a) ≤ ↑(C*K) * dist b a := by
        rw [ga,show dist (f b) (f b * P.lift (u a - u b)) = dist 1 (P.lift (u a - u b))
          from by simpa only [mul_one] using dist_mul_left (f b) 1 (P.lift (u a - u b))]
        have h₀ := hu.dist_le_mul a b
        rw [dist_eq_norm,dist_comm a b] at h₀
        rw [NNReal.coe_mul,mul_assoc]
        exact (hC _).trans (mul_le_mul_of_nonneg_left h₀ C.coe_nonneg)
      rw [old s hs]
      apply (dist_triangle _ (f b) _).trans
      refine (add_le_add (hL s hs b hb) step).trans_eq ?_
      have sb : s ≤ b := S.le_max' s hs
      have ba := (ha b hb).le
      rw [← mul_add,dist_comm s b,dist_comm b a,dist_comm s a,
        Real.dist_eq,Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr sb),
        abs_of_nonneg (sub_nonneg.mpr ba),abs_of_nonneg (sub_nonneg.mpr (sb.trans ba))]
      ring
    refine ⟨g,?_,?_⟩
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl|ht
      · rw [ga,P.add,hf b hb,Horizontal.lift,P.proj]
        abel
      · exact (congrArg P.p (old t ht)).trans (hf t ht)
    intro s h₁ t ht
    rcases Finset.mem_insert.mp h₁ with rfl|hs
    · rcases Finset.mem_insert.mp ht with rfl|ht
      · simp
      · rw [dist_comm,dist_comm s t]
        exact last _ ht
    rcases Finset.mem_insert.mp ht with rfl|ht
    · exact last _ hs
    rw [old _ hs,old _ ht]
    exact hL _ hs _ ht

end QINilpotent.PaperI.Geometry
