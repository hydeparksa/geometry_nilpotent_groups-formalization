module

public import QINilpotent.PaperII.Fibres.Identity
public import QINilpotent.PaperII.Shared.Haar

/-! A ball estimate, with the factor of four from the covering lemma
absorbed in the estimate, suffices to send null sets to
null sets. The image balls need not have common centres. -/
@[expose] public section
namespace QINilpotent.PaperII.Swept
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible Fibres

variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {ρ : Measure X} [OuterRegular ρ]
    [MeasurableSpace Y] {ν : Measure Y} {f : X → Y} {S : Set X} {C : ℝ≥0}

theorem null_image (c : 0 < C) (h : ∀ x ∈ S, ∀ r : ℝ, 0 < r →
    ν (f '' (S ∩ ball x (4*r))) ≤ (C : ENNReal) * ρ (ball x r))
    (n : ρ S = 0) : ν (f '' S) = 0 := by
  have b (U : Set X) (hu : S ⊆ U) (op : IsOpen U) : ν (f '' S) ≤ (C : ENNReal) * ρ U := by
    have balls : ∀ x ∈ S, ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ball x r ⊆ U := by
      intro x hx
      obtain ⟨r,hr,b⟩ := Metric.isOpen_iff.mp op x (hu hx)
      exact ⟨min r 1,by positivity,min_le_right _ _,(ball_subset_ball (min_le_left _ _)).trans b⟩
    choose! r pos bd inc using balls
    obtain ⟨u,us,disj,cover⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_ball
      S id r 1 bd 4 (by norm_num)
    have ct := disj.countable_of_isOpen (fun _ _ => isOpen_ball)
      fun x hx => ⟨x,mem_ball_self (pos x (us hx))⟩
    have incl : f '' S ⊆ ⋃ x ∈ u, f '' (S ∩ ball x (4*r x)) := by
      rintro _ ⟨y,hy,rfl⟩
      obtain ⟨x,hx,t⟩ := cover y hy
      exact mem_iUnion₂.mpr ⟨x,hx,_,⟨hy,t (mem_ball_self (pos y hy))⟩,rfl⟩
    calc
      _ ≤ _ := measure_mono incl
      _ ≤ ∑' x : u, ν (f '' (S ∩ ball x.val (4*r x.val))) := measure_biUnion_le ν ct _
      _ ≤ ∑' x : u, (C : ENNReal) * ρ (ball x.val (r x.val)) :=
        tsum_le_tsum fun x => h _ (us x.property) _ (pos _ (us x.property))
      _ = (C : ENNReal) * ρ (⋃ x ∈ u, ball x (r x)) := by
        rw [ENNReal.tsum_mul_left]
        exact congrArg ((C : ENNReal) * ·) (measure_biUnion ct disj (fun _ _ => measurableSet_ball)).symm
      _ ≤ _ := mul_le_mul_right (measure_mono (iUnion₂_subset fun x hx => inc x (us hx))) _
  have t : ν (f '' S) ≤ (C : ENNReal) * ρ S := by
    rw [Set.measure_eq_iInf_isOpen S ρ]
    simp only [ENNReal.mul_iInf_of_ne (ENNReal.coe_pos.mpr c).ne' ENNReal.coe_ne_top]
    exact le_iInf fun U => le_iInf fun h => le_iInf fun o => b U h o
  exact nonpos_iff_eq_zero.mp (by simpa [n] using t)

end QINilpotent.PaperII.Swept
