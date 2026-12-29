module

public import QINilpotent.PaperI.ListWeights.Regular

/-! A compactly supported symmetric comparison kernel of mass one. -/
@[expose] public section
namespace QINilpotent.PaperI.Transfer
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Measure PaperII
open scoped CompactlySupported ContDiff

variable {G : Type*} [Group G] [TopologicalSpace G]
    {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {σ : DyadicLaw G}
variable {D ρ R N : ℝ} {f k : C_c(G, ℝ)}

variable [FiniteDimensional ℝ L] [T2Space G]

noncomputable def tent (e : ExpChart G L) : C_c(G, ℝ) :=
  ⟨⟨fun g => max (1 - ‖e.exp.symm g‖) 0,
    (continuous_const.sub e.exp.symm.continuous.norm).sup continuous_const⟩,
    HasCompactSupport.of_support_subset_isCompact (compact_disc e 1) (by
      intro g h
      by_contra hn
      exact h (max_eq_right (sub_nonpos.mpr (le_of_not_ge (mt mem_disc.mpr hn)))))⟩

theorem tent_val (e : ExpChart G L) (g : G) : tent e g = max (1 - ‖e.exp.symm g‖) 0 := rfl

theorem tent_regular (e : ExpChart G L) : Regular e 1 1 (tent e) where
  outside g h := max_eq_right (sub_nonpos.mpr (le_of_not_ge (mt mem_disc.mpr h)))
  finite g := by
    rw [tent_val,abs_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self _ (norm_nonneg _)) zero_le_one
  lip g h := by
    rw [tent_val,tent_val,one_mul]
    apply (abs_max_sub_max_le_abs _ _ _).trans
    rw [sub_sub_sub_cancel_left,abs_sub_comm]
    exact abs_norm_sub_norm_le _ _

variable [MeasurableSpace G] [BorelSpace G] {ν : Measure G} [IsHaarMeasure ν]
    [IsTopologicalGroup G]

structure Bubble (e : ExpChart G L) (ν : Measure G) (f : C_c(G, ℝ)) : Prop where
  nonneg : ∀ g, 0 ≤ f g
  unit : (∫ g, f g ∂ν) = 1
  symmetric : reflect f = f
  regular : ∃ M, Regular e 1 M f
  lower : ∃ a : ℝ, 0 < a ∧ ∀ g ∈ disc e (1/2), a ≤ f g

theorem exists_bubble (e : ExpChart G L) (ν : Measure G) [IsHaarMeasure ν] :
    ∃ k : C_c(G, ℝ), Bubble e ν k := by
  let m := ∫ g, tent e g ∂ν
  have pos : 0 < m := (tent e).continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (tent e).hasCompactSupport' (fun g => le_max_right _ _)
    (x := e.exp 0) (by simp [tent_val])
  refine ⟨m⁻¹ • tent e,fun g => mul_nonneg (inv_nonneg.mpr pos.le) (le_max_right _ _),
    ?_,?_,⟨_,(tent_regular e).scale _⟩,m⁻¹ * (1/2),by positivity,?_⟩
  · change (∫ g, m⁻¹ * tent e g ∂ν) = 1
    rw [integral_const_mul]
    exact inv_mul_cancel₀ pos.ne'
  · ext g
    simp [reflect_val,tent_val,inv_log]
  · intro g hg
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr pos.le)
    exact le_max_of_le_left (by linarith [mem_disc.mp hg])

omit [FiniteDimensional ℝ L] [T2Space G] [BorelSpace G] [IsHaarMeasure ν] in
theorem Bubble.cost (b : Bubble e ν k) : massAbs ν k = 1 := by
  simpa only [massAbs,abs_of_nonneg (b.nonneg _)] using b.unit

end QINilpotent.PaperI.Transfer
