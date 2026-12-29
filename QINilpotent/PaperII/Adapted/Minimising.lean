module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Module.Alternating.Basic

/-! An elementary compactness argument for mult:metric. On successive
sublevel sets minimise the operator norm. Failure of attainment forces
these norms to diverge. -/
@[expose] public section
namespace QINilpotent.PaperII.Adapted
open Module Filter Topology Set Metric
open scoped RealInnerProductSpace InnerProduct

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V]

def Unimodular (a : V →L[ℝ] V) := |a.det| = 1

omit [FiniteDimensional ℝ V] in
theorem one_unimodular : Unimodular (1 : V →L[ℝ] V) := by
  change |LinearMap.det (LinearMap.id : V →ₗ[ℝ] V)| = 1
  rw [LinearMap.det_id,abs_one]

omit [FiniteDimensional ℝ V] in
theorem closed_unimodular [CompleteSpace V] : IsClosed {g : V →L[ℝ] V | Unimodular g} :=
  isClosed_eq ContinuousLinearMap.continuous_det.abs continuous_const

variable {F : (V →L[ℝ] V) → ℝ}

theorem least_norm (hf : Continuous F) {a : V →L[ℝ] V} (ha : Unimodular a) :
    ∃ b : V →L[ℝ] V, Unimodular b ∧ F b ≤ F a ∧
      ∀ g, Unimodular g → F g ≤ F a → ‖b‖ ≤ ‖g‖ := by
  let s := closedBall (0 : V →L[ℝ] V) ‖a‖ ∩ {g | Unimodular g} ∩ {g | F g ≤ F a}
  have cp : IsCompact s := ((isCompact_closedBall _ _).inter_right
    closed_unimodular).inter_right (isClosed_le hf continuous_const)
  have h : a ∈ s := ⟨⟨by simp,ha⟩,show F a ≤ F a from le_rfl⟩
  obtain ⟨b,hb,m⟩ := cp.exists_isMinOn ⟨a,h⟩ continuous_norm.continuousOn
  refine ⟨b,hb.1.2,hb.2,fun g hg hga => ?_⟩
  by_cases k : ‖g‖ ≤ ‖a‖
  · exact m (show g ∈ s from ⟨⟨by simpa using k,hg⟩,hga⟩)
  · exact (m h).trans (le_of_not_ge k)

theorem escaping (hf : Continuous F)
    (h : ¬∃ g, Unimodular g ∧ ∀ b, Unimodular b → F g ≤ F b) (R : ℝ) :
    ∃ g, Unimodular g ∧ R ≤ ‖g‖ ∧
      ∀ b, Unimodular b → F b ≤ F g → ‖g‖ ≤ ‖b‖ := by
  let a := (1 : V →L[ℝ] V)
  let s := closedBall (0 : V →L[ℝ] V) (max R ‖a‖) ∩ {g | Unimodular g}
  have cp : IsCompact s := (isCompact_closedBall _ _).inter_right closed_unimodular
  have ha : a ∈ s := ⟨by simp,one_unimodular⟩
  obtain ⟨x,hx,p⟩ := cp.exists_isMinOn ⟨a,ha⟩ hf.continuousOn
  push Not at h
  obtain ⟨y,hy,q⟩ := h x hx.2
  obtain ⟨g,hg,hgy,m⟩ := least_norm hf hy
  refine ⟨g,hg,?_,fun b hb k => m b hb (k.trans hgy)⟩
  by_contra! l
  exact (hgy.trans_lt q).not_ge (p (show g ∈ s from
    ⟨by simpa using l.le.trans (le_max_left R ‖a‖),hg⟩))

end QINilpotent.PaperII.Adapted
