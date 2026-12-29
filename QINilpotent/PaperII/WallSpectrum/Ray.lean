module

public import QINilpotent.PaperII.WallSpectrum.Stabiliser

/-! The ray test for a surviving homogeneous class of positive loss. -/
@[expose] public section
namespace QINilpotent.PaperII.WallSpectrum
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {a : V ≃ₗ[ℝ] V} {A B : L →L[ℝ] L} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {p : Fin s → L} {w : Fin s → ℝ} {N : Submodule ℝ L}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L}

theorem Setting.class_test (d : Setting H Y μ α θ) (f : Frame H μ α θ p w)
    (h : Words e i c σ q) {u : classes H q n j}
    (hu : u ∈ weight ((representation d.polar h n j).axis T) (lossWeight μ α j k))
    (nz : u ≠ 0) (fix : Fixed (representation d.polar h n j) Y α u)
    (hk : 0 < k) (max : value μ α θ j (lossWeight μ α j k) = ∑ j, w j) :
    positiveTest H (fullGroup H.horizontal) := by
  let ρ := representation d.polar h n j
  have r : Ray ρ Y (lossWeight μ α j k) (‖u‖⁻¹ • u) := by
    refine ⟨?_,Submodule.smul_mem _ _ hu,?_,?_⟩
    · have a := norm_pos_iff.mpr nz
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr a.le),inv_mul_cancel₀ a.ne']
    · intro X hx
      rw [map_smul]
      suffices ρ.d X u = 0 by rw [this,smul_zero]
      induction hx using raising_induction with
      | mem β hy X hx => exact d.raises f h hu max hx hy
      | zero => rw [map_zero]; rfl
      | add X Z _ _ r s => rw [map_add,add_apply,r,s,zero_add]
    · intro X hx
      rw [map_smul,fix.skew hx,smul_zero]
  exact ray_test d.polar (.self _) (tested d.polar h n j) d.torus d.regular r
    (d.nonnegative hk hu fix)
    ⟨coroot α,d.derived_coroot,d.positive_coroot (by rw [max]; exact d.maximum_pos f)⟩

end QINilpotent.PaperII.WallSpectrum
