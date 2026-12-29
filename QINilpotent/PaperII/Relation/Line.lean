module

public import QINilpotent.PaperII.Relation.Cancellation
public import QINilpotent.PaperII.Cofactor.Chain

/-! The image of a non-trivial horizontal line cannot have
constant horizontal projection. Its left velocity would vanish
everywhere. -/
@[expose] public section
namespace QINilpotent.PaperII.Relation
open Module Filter Topology Set Metric Weak Forms MeasureTheory NNReal
open MeasureTheory.Measure (IsHaarMeasure)
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
    {ξ η ζ : V →L[ℝ] ℝ} {C : Form V 2 →L[ℝ] ℂ}
    {A : V →ₗ[ℝ] V} {J K : V →L[ℝ] V} {a : G → ℂ}
    {P : L →L[ℝ] L} {b χ : G → ℝ} {x y : G}
    {E F W : Submodule ℝ V} {v w : V} {s : Set (Submodule ℝ V)}
    [LocallyCompactSpace G] [IsIsometricSMul G G] {B : G ≃ G} {k l : ℝ≥0}

theorem line_constant (H : Stratified e D i c) {f : ℝ → G} (hf : LocallyLipschitz f)
    (h : ∀ t, H.horizontal.p (f t) = H.horizontal.p (f 0)) (t : ℝ) : f t = f 0 := by
  have der (s : ℝ) : HasDerivAt (fun r => e.exp.symm (f r)) 0 s := by
    have d : HasDerivAt (fun r => H.horizontal.p (f r)) 0 s := by
      simp only [h]
      exact hasDerivAt_const _ _
    have z := H.lift_velocity hf d
    have u : e.leftVelocity (fun _ => 1) 0 s :=
      hasDerivAt_const s (e.exp.symm ((1:G)⁻¹ * 1))
    simpa using ExpChart.relative_velocity H.smooth u z
  exact e.exp.symm.injective (is_const_of_deriv_eq_zero (fun r => (der r).differentiableAt)
    (fun r => (der r).deriv) t 0)

theorem line_moves (H : Stratified e D i c) (hf : LipschitzWith k B) (nv : v ≠ 0) (x : G) :
    ¬∀ t, H.horizontal.p (B (path H.horizontal x v t)) = H.horizontal.p (B x) := by
  intro h
  obtain ⟨_,l⟩ := path_lip H.horizontal x v
  have z := line_constant H (hf.comp l).locallyLipschitz
    (fun t => (h t).trans (h 0).symm) 1
  have d := B.injective z
  change x * e.exp (i ((1:ℝ) • v)) = x * e.exp (i ((0:ℝ) • v)) at d
  exact nv (by simpa using H.injective (e.exp.injective (mul_left_cancel d)))

omit [LocallyCompactSpace G] in
theorem line_derivative (H : Stratified e D i c) (hf : LipschitzWith k B) {t : ℝ}
    (h : blockAt H.horizontal B (path H.horizontal x v t) A) :
    HasDerivAt (fun s => H.horizontal.p (B (path H.horizontal x v s))) (A v) t := by
  have p := (compatible hf.locallyLipschitz h).1
  have q : pansuAt D B (path H.horizontal x v t) := by
    obtain ⟨M,lim,_,_⟩ := h
    exact ⟨M,lim,lim.continuous hf.locallyLipschitz⟩
  have d := H.block_deriv q v
  rw [← p]
  rw [hasDerivAt_iff_tendsto_slope_zero] at d ⊢
  simpa only [Stratified.along,Function.comp_apply,path,Horizontal.lift,
    show H.horizontal.incl = i from rfl,map_smul,zero_add,zero_smul,e.zero,mul_one,
    mul_assoc,← e.line] using! d

end QINilpotent.PaperII.Relation
