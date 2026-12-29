module

public import QINilpotent.PaperII.Admissible.Borel

/-! A locally integrable signed density is determined on a Borel
set by its integrals on compact subsets. -/
@[expose] public section
namespace QINilpotent.PaperII.Fibres
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible

variable {A : Type*} [TopologicalSpace A] [T2Space A] [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A]
    {μ : Measure A} [InnerRegular μ] {r : A → ℝ} {S : Set A}

theorem nonpositive (m : MeasurableSet S) (a : LocallyIntegrable r μ)
    (h : ∀ K ⊆ S, IsCompact K → (∫ x in K, r x ∂μ) = 0) :
    ∀ᵐ x ∂μ, x ∈ S → r x ≤ 0 := by
  let g := a.aestronglyMeasurable.mk r
  have eq : r =ᵐ[μ] g := a.aestronglyMeasurable.ae_eq_mk
  have mg : Measurable g := a.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have z : μ (S ∩ {x | 0 < g x}) = 0 := by
    by_contra hn
    obtain ⟨K,b,c,p⟩ := (m.inter (measurableSet_lt measurable_const mg)).exists_lt_isCompact
      (pos_iff_ne_zero.mpr hn)
    have w : 0 ≤ᵐ[μ.restrict K] g :=
      (ae_restrict_mem c.measurableSet).mono fun x hx => (show 0 < g x from (b hx).2).le
    have q : r =ᵐ[μ.restrict K] g := ae_restrict_of_ae eq
    have t : 0 < ∫ x in K, g x ∂μ := by
      apply (setIntegral_pos_iff_support_of_nonneg_ae w
        ((a.integrableOn_isCompact c).congr q)).mpr
      exact p.trans_le (measure_mono fun x hx => ⟨(show 0 < g x from (b hx).2).ne',hx⟩)
    rw [← integral_congr_ae q,h K (b.trans inter_subset_left) c] at t
    exact lt_irrefl _ t
  filter_upwards [eq,ae_iff.mpr (show μ {x | ¬ (x ∉ S ∩ {x | 0 < g x})} = 0 from
    by simpa only [not_not,ofPred_mem_eq] using z)] with x he w
  intro hx
  rw [he]
  exact le_of_not_gt fun t => w ⟨hx,t⟩

theorem compact_zero (m : MeasurableSet S) (a : LocallyIntegrable r μ)
    (h : ∀ K ⊆ S, IsCompact K → (∫ x in K, r x ∂μ) = 0) :
    ∀ᵐ x ∂μ, x ∈ S → r x = 0 := by
  have b := nonpositive m a.neg (fun K b c => by simp [integral_neg,h K b c])
  filter_upwards [nonpositive m a h,b] with x p n
  exact fun hx => le_antisymm (p hx) (neg_nonpos.mp (n hx))

end QINilpotent.PaperII.Fibres
