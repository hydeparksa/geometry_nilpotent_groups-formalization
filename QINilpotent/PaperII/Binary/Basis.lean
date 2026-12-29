module

public import QINilpotent.PaperII.Binary.Parity

/-! The horizontal string spans in the case of one parameter. -/
@[expose] public section
namespace QINilpotent.PaperII.RankOne
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul Cut LastLowering WallVolume
open scoped Submodule

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Y Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}

namespace Data
variable (d : Data M D α U) (h : Summit M D μ x)
variable {m q j i : ℕ}

include d h

theorem word_rung (p : finrank ℝ U = 1) (a : ‖u‖ = 1)
    (w : Word M μ (nodes M D) ν y) :
    ∃ (j : ℕ) (t : ℝ), ν = μ - (j:ℝ) • α ∧ y = t • d.rung x u j := by
  induction w with
  | start m =>
    obtain ⟨r,rfl⟩ := h.scalar m
    exact ⟨0,r,by simp,by rw [rung_zero]⟩
  | @lower ν y β X w b z ih =>
    have f : β ∈ positive M D := b.1
    rw [d.single,Set.mem_singleton_iff] at f
    subst β
    rw [← d.range] at z
    obtain ⟨v,rfl⟩ := z
    obtain ⟨s,rfl⟩ := exists_smul_eq_of_finrank_eq_one (K := ℝ) p
      (show u ≠ 0 by intro g; simp [g] at a) v
    obtain ⟨j,t,rfl,rfl⟩ := ih
    refine ⟨j+1,s*t,?_,?_⟩
    · rw [Nat.cast_succ,add_smul,one_smul,sub_sub]
    rw [map_smul,map_smul,smul_apply,d.rung_succ,smul_smul]
    rw [mul_comm]

theorem rung_at (p : finrank ℝ U = 1) (a : ‖u‖ = 1)
    (m : y ∈ hSpace T (μ - (j:ℝ) • α)) : ∃ t : ℝ, y = t • d.rung x u j := by
  suffices y ∈ ℝ ∙ d.rung x u j from by
    obtain ⟨t,g⟩ := Submodule.mem_span_singleton.mp this
    exact ⟨t,g.symm⟩
  refine (h.at_weight _).trans (show Submodule.span ℝ _ ≤ ℝ ∙ d.rung x u j from ?_) m
  refine Submodule.span_le.mpr ?_
  intro z w
  obtain ⟨k,t,g,rfl⟩ := d.word_rung h p a w
  have b : j = k := Nat.cast_injective (smul_left_injective ℝ d.ne (sub_right_inj.mp g))
  subst k
  exact Submodule.mem_span_singleton.mpr ⟨t,rfl⟩

theorem rung_past (e : μ (coroot α) = q) (a : ‖u‖ = 1) (b : q < j) : d.rung x u j = 0 := by
  induction j, b using Nat.le_induction with
  | base => exact (d.rung_end h e a).2
  | succ j _ ih => rw [rung_succ,ih,map_zero]

theorem rung_induction (p : finrank ℝ U = 1) (a : ‖u‖ = 1) (e : μ (coroot α) = q)
    {P : V → Prop} (gen : ∀ j ≤ q, P (d.rung x u j)) (zero : P 0)
    (add : ∀ y z, P y → P z → P (y+z)) (smul : ∀ (t : ℝ) y, P y → P (t • y)) (y : V) :
    P y := by
  have t : y ∈ Submodule.span ℝ (vectors M μ (nodes M D)) := by rw [h.words]; trivial
  induction t using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨β,w⟩ := hz
    obtain ⟨j,r,_,rfl⟩ := d.word_rung h p a w
    apply smul
    rcases le_or_gt j q with l | l
    · exact gen j l
    rw [d.rung_past h e a l]
    exact zero
  | zero => exact zero
  | add y z _ _ r s => exact add y z r s
  | smul t y _ r => exact smul t y r

end Data

end QINilpotent.PaperII.RankOne
