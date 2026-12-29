module

public import QINilpotent.PaperII.PlaneLaw.Events

/-! A countable dense set of available forms suffices at any prescribed tolerance. -/
@[expose] public section
namespace QINilpotent.PaperII.PlaneTest
open Module Filter Topology Set Metric NNReal Forms MeasureTheory Leaf
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped RealInnerProductSpace InnerProduct ContDiff
open MatrixGroup Variation Adapted Orbit
open scoped Submodule

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {J : Subgroup (V ≃ₗ[ℝ] V)} {R S B : Submodule ℝ V} {d : ℕ}
    {L : E →L[ℝ] V} {P A C : V →L[ℝ] V}
variable {W : Submodule ℝ (Form V d)} {α : Form V d}
variable {ε : ℝ}

open TopologicalSpace

def closeTo (α β : Form V d) (ε : ℝ) : Set (V →L[ℝ] V) :=
  {A | ‖(α - β).compContinuousLinearMap A‖ < ε}

theorem close_open (α β : Form V d) (ε : ℝ) : IsOpen (closeTo α β ε) := by
  have t : ContDiff ℝ ∞ (fun A : V →L[ℝ] V => (α - β).compContinuousLinearMap A) :=
    smooth_pull contDiff_const contDiff_id
  exact isOpen_lt t.continuous.norm continuous_const

theorem close_exists (p : 0 < ε)
    (t : ∃ β ∈ W, (α - β).compContinuousLinearMap A = 0) :
    ∃ i, A ∈ closeTo α (denseSeq W i).val ε := by
  obtain ⟨β,m,z⟩ := t
  let C := ‖A‖ ^ Fintype.card (Fin d)
  have c : 0 ≤ C := by unfold C; positivity
  obtain ⟨i,u⟩ := (denseRange_denseSeq W).exists_dist_lt (⟨β,m⟩ : W)
    (div_pos p (show 0 < C+1 by positivity))
  let γ := (denseSeq W i).val
  change dist β γ < _ at u
  rw [dist_eq_norm,lt_div_iff₀ (by positivity)] at u
  have e : (α-γ).compContinuousLinearMap A = (β-γ).compContinuousLinearMap A := by
    have r : (α-γ).compContinuousLinearMap A =
        (α-β).compContinuousLinearMap A + (β-γ).compContinuousLinearMap A := by
      apply ContinuousAlternatingMap.ext
      intro v
      change α _ - γ _ = (α _ - β _) + (β _ - γ _)
      abel
    rw [r,z,zero_add]
  refine ⟨i,show ‖(α-γ).compContinuousLinearMap A‖ < ε from ?_⟩
  rw [e]
  apply lt_of_le_of_lt (ContinuousAlternatingMap.norm_compContinuousLinearMap_le _ A)
  change ‖β-γ‖ * C < _
  linarith [norm_nonneg (β-γ)]

end QINilpotent.PaperII.PlaneTest
