module

public import QINilpotent.PaperI.ExampleEngel.Twist

/-! A common bilipschitz constant and all higher bounds for the only varying block in the left differential. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Engel
open Module Set Filter Topology
open scoped ContDiff
open Heis (Plane area)

open Paths
theorem frame_derivatives (r : ℝ) (m : ℕ) :
    ∃ B, ∀ v, ‖iteratedFDeriv ℝ m (fderiv ℝ (Twist.f r)) v‖ ≤ B := by
  simp only [norm_iteratedFDeriv_fderiv]
  exact Twist.bounded r m

theorem bounded (r : ℝ) : ∃ K : ℝ, 1 ≤ K ∧ BoundedFrame e (F r) K := by
  obtain ⟨B,hB⟩ := Twist.bounded r 0
  let K := max 1 B
  have hk : 1 ≤ K := le_max_left _ _
  refine ⟨K,hk,fun γ t v h => ⟨_,speed r h,?_⟩⟩
  have bound : ‖fderiv ℝ (Twist.f r) (γ t).v‖ ≤ K := by
    rw [← norm_iteratedFDeriv_one]
    exact (hB (γ t).v).trans (le_max_right 1 _)
  have he := le_mul_of_one_le_left (norm_nonneg v) hk
  unfold frame
  rw [Prod.norm_def,Prod.norm_def,max_le_iff,max_le_iff]
  refine ⟨⟨(norm_fst_le v.1).trans ((norm_fst_le v).trans he),?_⟩,(norm_snd_le v).trans he⟩
  exact ((fderiv ℝ (Twist.f r) (γ t).v).le_of_opNorm_le bound _).trans
    (mul_le_mul_of_nonneg_left ((norm_snd_le v.1).trans (norm_fst_le v)) (zero_le_one.trans hk))

theorem bilipschitz (r : ℝ) : ∃ K : ℝ, Bi e (F r) K := by
  obtain ⟨B,hB,b⟩ := bounded r
  obtain ⟨D,_,d⟩ := bounded (-r)
  refine ⟨max B D,bi e smooth (hB.trans (le_max_left _ _)) (cont r) (cont (-r))
    ?_ ?_ (inverse r) (by simpa using! inverse (-r))⟩
  · intro γ t v h
    obtain ⟨w,hw,hv⟩ := b _ _ _ h
    exact ⟨w,hw,hv.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩
  intro γ t v h
  obtain ⟨w,hw,hv⟩ := d _ _ _ h
  exact ⟨w,hw,hv.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩

end QINilpotent.PaperI.Examples.Engel
