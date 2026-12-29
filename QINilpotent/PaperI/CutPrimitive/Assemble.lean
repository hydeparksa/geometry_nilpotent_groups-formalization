module

public import QINilpotent.PaperI.CutPrimitive.Commutator

/-! One projection sequence for all unipotent twists and all one-cocycles. -/
@[expose] public section
namespace QINilpotent.PaperI.Cuts
open Module Set
open Filter Topology
open scoped RealInnerProductSpace

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
namespace Twist
variable {S : Action G E} {ρ : G →* Module.End ℝ V}
variable [CompleteSpace E] [Group.IsNilpotent G]
variable [TopologicalSpace G] [SecondCountableTopology G]
open Tower

omit [Group.IsNilpotent G] in
theorem slice_add (S : Action G E) (i : ℕ) (x : E) :
    (R S (i+1)).perp.P x = (R S i).perp.P x + (slice S i).P x := by
  rw [Space.proj_perp,Space.proj_perp,Tower.next,Space.proj_drop _ _ (piece S i).1]
  abel

theorem on_cut (hu : Unipotent ρ) {c : G → V →ₗ[ℝ] E} (hc : Cocycle S ρ c) (i : ℕ) :
    ∃ p : V →ₗ[ℝ] E, (∀ v, p v ∈ (R S i).Wᗮ) ∧
      ∀ g v, δ S ρ p g v = (R S i).perp.P (c g v) := by
  induction i with
  | zero =>
    refine ⟨0,fun _ => Submodule.zero_mem _,fun g v => ?_⟩
    rw [Space.proj_perp,Space.eq _ (show c g v ∈ (R S 0).W from Submodule.mem_top)]
    simp [δ]
  | succ i ih =>
    obtain ⟨p,hp,he⟩ := ih
    obtain ⟨q,hq,hf⟩ := on_block (piece S i).2 hu (hc.cut (slice S i))
      (fun g v => (slice S i).mem _)
    refine ⟨p+q,fun v => ?_,fun g v => ?_⟩
    · apply Submodule.add_mem
      · exact Submodule.orthogonal_le (anti S (Nat.le_succ i)) (hp v)
      · exact Submodule.orthogonal_le
          (show (R S (i+1)).W ≤ (slice S i).Wᗮ from fun _ hx => hx.2)
          ((slice S i).W.le_orthogonal_orthogonal (hq v))
    · have hδ : δ S ρ (p+q) g = δ S ρ p g + δ S ρ q g := by
        unfold δ
        rw [map_add]
        abel
      rw [hδ,LinearMap.add_apply,he,hf,slice_add]
      rfl

end Twist

end QINilpotent.PaperI.Cuts
