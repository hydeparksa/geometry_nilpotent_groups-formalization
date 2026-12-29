module

public import QINilpotent.PaperII.AuditLength.Transport

/-! Left translations preserve the intrinsic distance, and dilations are
similarities. The existing calculus therefore applies in this exact metric. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit.Length
open Module MeasureTheory Measure Filter Topology Set Metric NNReal Weak
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L}
    {D : Dilations G} {c : ℕ} (H : Stratified e D i c)
    [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] [IsIsometricSMul G G]

include H

theorem left (a x y : G) : horizontalDist e i (a*x) (a*y) = horizontalDist e i x y := by
  have sm : smooth e e.exp.symm := by
    simpa only [smooth,Homeomorph.symm_comp_self] using (contDiff_id (𝕜 := ℝ) (E := L) (n := ∞))
  have b (a x y : G) : horizontalDist e i (a*x) (a*y) ≤ horizontalDist e i x y := by
    have d := scale_le H (A := fun z => a*z) zero_lt_one
      (smoothLaw.translate H.smooth sm a) (by intros; simp [mul_assoc]) x y
    simpa using d
  exact le_antisymm (b a x y) (by simpa using b a⁻¹ (a*x) (a*y))

theorem dilate {r : ℝ} (p : 0 < r) (x y : G) :
    horizontalDist e i (D.δ r x) (D.δ r y) = r * horizontalDist e i x y := by
  have b {r : ℝ} (p : 0 < r) (x y : G) :
      horizontalDist e i (D.δ r x) (D.δ r y) ≤ r * horizontalDist e i x y := by
    apply scale_le H (A := D.δ r) p
    · simpa only [smooth,Function.comp_def,← D.linear_exp e p,e.exp.symm_apply_apply] using (D.linear e r).contDiff (n := ∞)
    intro g t v
    rw [map_mul,← map_smul,H.scale p,smul_comm r,map_smul i t]
  apply le_antisymm (b p x y)
  have w := b (inv_pos.mpr p) (D.δ r x) (D.δ r y)
  simp only [← H.generates.symm p,MulEquiv.symm_apply_apply,le_inv_mul_iff₀ p] at w
  exact w

theorem isometric : let _ := metric H; IsIsometricSMul G G := by
  have b := left H
  let _ := metric H
  exact ⟨fun a => Isometry.of_dist_eq (b a)⟩

noncomputable def dilations (H : Stratified e D i c) : @Dilations G _ (metric H) :=
  @Dilations.mk G _ (metric H) D.δ (fun p => dilate H p)

theorem strata (j : ℕ) :
    @stratum G L V _ (metric H) _ _ _ _ _ e i j = stratum e i j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [stratum,ih]

theorem stratified : @Stratified G L V _ (metric H) _ _ _ _ _ e (dilations H) i c := by
  refine @Stratified.mk G L V _ (metric H) _ _ _ _ _ e (dilations H) i c
    H.smooth H.injective (fun p => H.scale p) ?_ ?_
  · simpa only [strata H] using H.total
  exact (strata H c).trans H.stop

end QINilpotent.PaperII.Audit.Length
