module

public import QINilpotent.PaperII.Leaf.Rank

/-! On the support of a face density the image span can be
read from the parametrisation of that face alone. -/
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

noncomputable def sideMap (x : E) (r : ℝ) (v : Fin (d+1) → E) (j : Side d) (t : Box d) :=
  x + r • offset v j t

omit [FiniteDimensional ℝ W] in
theorem side_affine (x : E) (r : ℝ) (v : Fin (d+1) → E) (j : Side d) :
    ∃ a : E, sideMap x r v j = fun t => a + (r • frame (j.1.removeNth v)) t := by
  refine ⟨x + r • ((if j.2 then (1:ℝ) else 0) • v j.1),?_⟩
  funext t
  simp only [sideMap,offset,frame_insert,smul_add,add_assoc]
  rfl

theorem side_lip (x : E) (r : ℝ) (v : Fin (d+1) → E) (j : Side d) :
    ∃ l, LipschitzWith l (sideMap x r v j) := by
  obtain ⟨a,ha⟩ := side_affine x r v j
  rw [ha]
  let L := r • frame (j.1.removeNth v)
  refine ⟨‖L‖₊,LipschitzWith.of_dist_le_mul fun t u => ?_⟩
  rw [dist_add_left]
  exact L.lipschitzWith.dist_le_mul _ _

omit [FiniteDimensional ℝ W] in
theorem side_derivative {t : Box d} (h : DifferentiableAt ℝ f (sideMap x r v j t)) :
    HasFDerivAt (f ∘ sideMap x r v j)
      ((fderiv ℝ f (sideMap x r v j t)).comp (r • frame (j.1.removeNth v))) t := by
  apply h.hasFDerivAt.comp
  obtain ⟨a,ha⟩ := side_affine x r v j
  rw [ha]
  exact (r • frame (j.1.removeNth v)).hasFDerivAt.const_add a

theorem side_good {t : Box d} (hr : r ≠ 0) (h : DifferentiableAt ℝ f (sideMap x r v j t))
    (nz : minor f α (j.1.removeNth v) (sideMap x r v j t) ≠ 0)
    (Φ : Submodule ℝ W → ℝ) :
    Good (f ∘ sideMap x r v j)
      (fun z => Φ (imageSpan f (j.1.removeNth v) (sideMap x r v j z))) Φ t := by
  have dt := side_derivative h
  have inj := frame_injective nz hr
  refine ⟨dt.differentiableAt,dt.fderiv.symm ▸ inj,congrArg Φ ?_⟩
  symm
  unfold plane
  rw [dt.fderiv]
  apply Submodule.eq_of_le_of_finrank_le (frame_range ..)
  rw [LinearMap.finrank_range_of_inj inj,imageSpan,finrank_span_eq_card (independent nz)]
  simp [Box]

end QINilpotent.PaperII.Leaf
