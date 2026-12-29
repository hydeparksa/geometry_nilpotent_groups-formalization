module

public import QINilpotent.PaperI.MovingChoice.Jensen
public import Mathlib.MeasureTheory.Measure.Support

/-! A maximal law lives on extreme points. Support on the space of pairs avoids any choice of a countable dense family of tests. -/
@[expose] public section
namespace QINilpotent.PaperI.Hull.Decomposition
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open TopologicalSpace Metric

variable {X ι : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (I : ι → C(X,ℝ))

def Extreme (x : X) := ∀ y z, Mid I x y z → y = z

omit [CompactSpace X] [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
theorem mid_closed : IsClosed {u : X × X × X | Mid I u.1 u.2.1 u.2.2} := by
  let S (i : ι) := {u : X × X × X | I i u.1 = (I i u.2.1 + I i u.2.2)/2}
  rw [show {u : X × X × X | Mid I u.1 u.2.1 u.2.2} = ⋂ i, S i by ext; simp [S,Mid]]
  exact isClosed_iInter fun i => isClosed_eq ((I i).continuous.comp continuous_fst)
    ((((I i).continuous.comp (continuous_fst.comp continuous_snd)).add
      ((I i).continuous.comp (continuous_snd.comp continuous_snd))).div_const 2)

variable {I} {σ : ProbabilityMeasure X} (sep : ∀ x y, (∀ i, I i x = I i y) → x = y)
    (max : MaximalVariance I σ)
include sep max

omit [T2Space X] in
theorem split_diagonal {y z : X → X} (hy : Measurable y) (hz : Measurable z)
    (h : ∀ x, Mid I x (y x) (z x)) :
    ∀ᵐ x ∂(σ : Measure X), y x = z x := by
  let u := fun x => (y x,z x)
  have hu : Measurable u := hy.prodMk hz
  let ρ := Measure.map u (σ : Measure X)
  have he (i : ι) : ρ.support ⊆ {p | I i p.1 = I i p.2} := by
    have hc := isClosed_eq ((I i).continuous.comp (continuous_fst (Y := X)))
      ((I i).continuous.comp continuous_snd)
    apply Measure.support_subset_of_isClosed hc
    exact (ae_map_iff hu.aemeasurable hc.measurableSet).mpr (jensen hy hz max h i)
  have hf : ∀ᵐ p ∂ρ, p ∈ ρ.support := Measure.support_mem_ae
  exact ae_of_ae_map hu.aemeasurable (p := fun p => p.1 = p.2)
    (hf.mono fun p hp => sep p.1 p.2 fun i => he i hp)

theorem extreme_ae : ∀ᵐ x ∂(σ : Measure X), Extreme I x := by
  let _ := metrizableSpaceMetric X
  have : Nonempty X := (Measure.nonempty_support (μ := (σ : Measure X))
    (NeZero.ne _)).to_subtype.map Subtype.val
  have no_gap (n : ℕ) : ∀ᵐ x ∂(σ : Measure X), ∀ y z, Mid I x y z →
      ¬ 1/((n:ℝ)+1) ≤ dist y z := by
    let S := {u : X × X × X | Mid I u.1 u.2.1 u.2.2} ∩
      {u : X × X × X | 1/((n:ℝ)+1) ≤ dist u.2.1 u.2.2}
    have hs : IsClosed S := (mid_closed I).inter (isClosed_le continuous_const
      ((continuous_fst.comp continuous_snd).dist (continuous_snd.comp continuous_snd)))
    obtain ⟨f,hf,h⟩ := compact_choice_partial hs (measurable_id.prodMk measurable_id)
    have hm (x : X) : Mid I x (f x).1 (f x).2 := by
      rcases h x with h'|⟨he,_⟩
      · exact h'.1
      · rw [he]
        intro i
        simp only [id_eq]
        ring
    filter_upwards [split_diagonal sep max hf.fst hf.snd hm] with x hx y z hy hz
    rcases h x with h'|⟨_,hn⟩
    · have h₀ : 1/((n:ℝ)+1) ≤ dist (f x).1 (f x).2 := h'.2
      rw [hx,dist_self] at h₀
      exact (not_lt_of_ge h₀) (by positivity)
    · exact hn ⟨(y,z),hy,hz⟩
  filter_upwards [ae_all_iff.mpr no_gap] with x hx y z hy
  by_contra hn
  obtain ⟨n,h⟩ := exists_nat_one_div_lt (dist_pos.mpr hn)
  exact hx n y z hy h.le

end QINilpotent.PaperI.Hull.Decomposition
