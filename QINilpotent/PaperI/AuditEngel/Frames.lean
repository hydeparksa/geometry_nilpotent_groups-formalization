module

public import QINilpotent.PaperI.AuditEngel.Block

/-! All iterated left derivatives of the velocity are uniformly bounded. Each new derivative acts on the plane variable by a constant direction. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Engel
open Module Set
open Filter Topology Scaling Bundle Manifold Metric
open scoped ContDiff Manifold RealInnerProductSpace

open Heis (Plane area)
open Paths
theorem left_step {a : Plane → L →L[ℝ] L} (h : ContDiff ℝ ∞ a) (g : G) (v : L) :
    fderiv ℝ (fun t => a (g * e.exp t).v) 0 v = fderiv ℝ a g.v (proj v) := by
  have p := proj.hasFDerivAt (x := 0)
  let u := fun z => g.v + proj z
  have k := ((h.differentiable (by simp)) (u 0)).hasFDerivAt.comp 0 (p.const_add g.v)
  change fderiv ℝ (a ∘ u) 0 v = _
  rw [k.fderiv,ContinuousLinearMap.comp_apply,show u 0 = g.v by simp [u]]

theorem iterates (r : ℝ) (n m : ℕ) :
    ∃ B, ∀ w : Fin n → L, ‖w‖ ≤ 1 → ∃ a : Plane → L →L[ℝ] L,
      ContDiff ℝ ∞ a ∧ (∀ p, ‖iteratedFDeriv ℝ m a p‖ ≤ B) ∧
        ∀ x, Hull.frame e e (F r) n w x = a x.v := by
  induction n generalizing m with
  | zero =>
    obtain ⟨B,h⟩ := block_bound r m
    exact ⟨B,fun w _ => ⟨block r,block_smooth r,h,block_zero r w⟩⟩
  | succ n ih =>
    obtain ⟨B,h⟩ := ih (m+1)
    refine ⟨B,fun w hw => ?_⟩
    have h₀ : ‖proj (w 0)‖ ≤ 1 := (norm_snd_le (w 0).1).trans
      ((norm_fst_le (w 0)).trans ((norm_le_pi_norm _ _).trans hw))
    have h₁ : ‖Fin.tail w‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i =>
      (norm_le_pi_norm w i.succ).trans hw
    obtain ⟨a,ha,b,k⟩ := h _ h₁
    have sa := ha.fderiv_right (m := ∞) (by simp)
    refine ⟨fun p => fderiv ℝ a p (proj (w 0)),sa.clm_apply contDiff_const,?_,?_⟩
    · intro p
      refine (norm_iteratedFDeriv_clm_apply_const sa.contDiffAt (by simp)).trans ?_
      rw [norm_iteratedFDeriv_fderiv]
      exact (mul_le_of_le_one_left (norm_nonneg _) h₀).trans (b _)
    · intro g
      rw [Hull.frame]
      simp_rw [k]
      exact left_step ha _ _

theorem uniform_frames (r : ℝ) :
    Hull.UniformFrames e e (fun _ : Unit => F r) := by
  intro n
  obtain ⟨B,h⟩ := iterates r n 0
  refine ⟨B,fun _ x w hw => ?_⟩
  obtain ⟨a,_,b,k⟩ := h _ hw
  rw [k]
  simpa only [norm_iteratedFDeriv_zero] using b x.v

end QINilpotent.PaperI.Examples.Engel
