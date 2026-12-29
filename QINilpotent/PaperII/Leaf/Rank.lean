module

public import QINilpotent.PaperII.Leaf.Lipschitz

/-! A non-zero face minor identifies the image of the face
derivative. When the full derivative has rank at most d, the two
images coincide. -/
@[expose] public section
namespace QINilpotent.PaperII.Leaf
open Module Filter Topology Set Metric MeasureTheory NNReal
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped ContDiff

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {d : ℕ} {r : ℝ} {x : E}
    {v : Fin (d+1) → E} {i : Fin (d+1)} {j : Fin (d+1) × Bool}
open Forms
variable [FiniteDimensional ℝ W] {θ : W → Form W d} {f : E → W} {k : ℝ≥0}
variable {α : Form W d} {Φ : Submodule ℝ W → ℝ} {w : Fin d → E}

noncomputable def imageSpan (f : E → W) (w : Fin d → E) (x : E) :=
  Submodule.span ℝ (range (fderiv ℝ f x ∘ w))

noncomputable def minor (f : E → W) (α : Form W d) (w : Fin d → E) (x : E) :=
  α (fderiv ℝ f x ∘ w)

omit [FiniteDimensional ℝ W] in
theorem independent (h : minor f α w x ≠ 0) : LinearIndependent ℝ (fderiv ℝ f x ∘ w) :=
  minor_independent (θ := fun _ => α) (x := x) (w := w) (f := f) h

theorem image_eq (h : minor f α w x ≠ 0) (b : finrank ℝ (plane f x) ≤ d) :
    imageSpan f w x = plane f x := by
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨w i,rfl⟩
  rw [imageSpan,finrank_span_eq_card (independent h),Fintype.card_fin]
  exact b

omit [FiniteDimensional ℝ W] in
theorem frame_injective (h : minor f α w x ≠ 0) (hr : r ≠ 0) :
    Function.Injective ((fderiv ℝ f x).comp (r • frame w)) := by
  apply (LinearMap.ker_eq_bot (f := ((fderiv ℝ f x).comp (r • frame w)).toLinearMap)).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro u hu
  change fderiv ℝ f x (r • frame w u) = 0 at hu
  rw [map_smul,smul_eq_zero_iff_right hr,frame_apply,map_sum] at hu
  simp only [map_smul] at hu
  exact funext (Fintype.linearIndependent_iff.mp (independent h) u hu)

omit [FiniteDimensional ℝ W] in
theorem frame_range (r : ℝ) (x : E) (w : Fin d → E) (f : E → W) :
    LinearMap.range ((fderiv ℝ f x).comp (r • frame w)).toLinearMap ≤ imageSpan f w x := by
  rintro _ ⟨u,rfl⟩
  change fderiv ℝ f x (r • frame w u) ∈ _
  rw [map_smul,frame_apply,map_sum]
  apply Submodule.smul_mem
  refine Submodule.sum_mem _ (fun j _ => ?_)
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self j))

end QINilpotent.PaperII.Leaf
