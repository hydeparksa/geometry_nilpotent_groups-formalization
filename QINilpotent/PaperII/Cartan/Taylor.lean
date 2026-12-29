module

public import QINilpotent.PaperII.Cartan.Diagonal
public import QINilpotent.PaperII.Paths.Uniform

/-! First and second order estimates on bounded sets. We use
the same Lipschitz bound for the differential at fixed width and
in the varying normalised frame. -/
@[expose] public section
namespace QINilpotent.PaperII.Cartan
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Degree Forms Weak
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [FiniteDimensional ℝ L]
    {P : (L →L[ℝ] L) → ℝ} (hp : HomologyTest e D P) {r : ℝ}

include hp

omit [IsTopologicalGroup G] in
theorem HomologyTest.d_bound (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ J : L →L[ℝ] L, ‖J‖ ≤ M →
      ‖fderiv ℝ P J - fderiv ℝ P (ContinuousLinearMap.id ℝ L)‖ ≤
        C*‖J - ContinuousLinearMap.id ℝ L‖ ∧
      ‖P J - P (ContinuousLinearMap.id ℝ L) -
        fderiv ℝ P (ContinuousLinearMap.id ℝ L) (J - ContinuousLinearMap.id ℝ L)‖ ≤
        C*‖J - ContinuousLinearMap.id ℝ L‖^2 := by
  let I := ContinuousLinearMap.id ℝ L
  let S := closedBall (0 : L →L[ℝ] L) (max M 1)
  have sm := hp.smooth.fderiv_right (m := 1) (by simp)
  obtain ⟨C,hC⟩ := sm.locallyLipschitz.locallyLipschitzOn
    |>.exists_lipschitzOnWith_of_compact (show IsCompact S from isCompact_closedBall _ _)
  have hi : I ∈ S := mem_closedBall_zero_iff.mpr
    (ContinuousLinearMap.norm_id_le.trans (le_max_right _ _))
  have b (A : L →L[ℝ] L) (ha : A ∈ S) :
      ‖fderiv ℝ P A - fderiv ℝ P I‖ ≤ C*‖A - I‖ := by
    simpa only [dist_eq_norm] using hC.dist_le_mul A ha I hi
  refine ⟨C,C.coe_nonneg,fun J hJ => ?_⟩
  have hj : J ∈ S := mem_closedBall_zero_iff.mpr (hJ.trans (le_max_left _ _))
  refine ⟨b J hj,?_⟩
  rw [sq,← mul_assoc]
  have sub := (convex_closedBall (0 : L →L[ℝ] L) (max M 1)).segment_subset hi hj
  apply (convex_segment I J).norm_image_sub_le_of_norm_fderiv_le'
    (fun x _ => hp.smooth.differentiable (by simp) x) _ (left_mem_segment ℝ I J)
    (right_mem_segment ℝ I J)
  intro x hx
  refine (b x (sub hx)).trans (mul_le_mul_of_nonneg_left ?_ C.coe_nonneg)
  rw [← dist_eq_norm,← dist_eq_norm]
  exact (convex_closedBall I (dist J I)).segment_subset
    (mem_closedBall_self dist_nonneg) (mem_closedBall.mpr le_rfl) hx

omit [IsTopologicalGroup G] in
theorem HomologyTest.split_flux (hr : 0 < r) (ξ : L →L[ℝ] ℝ) (k u : L)
    {A J : L →L[ℝ] L} (h : ∀ v, D.linear e r (A v) = J (D.linear e r v)) :
    fluxError e P ξ k J (D.linear e r u) =
      fderiv ℝ P (ContinuousLinearMap.id ℝ L)
        (ξ.smulRight ((e.psi k - ContinuousLinearMap.id ℝ L) (D.linear e r u))) +
      (fderiv ℝ P (ContinuousLinearMap.id ℝ L) - fderiv ℝ P A)
        ((ξ.comp (D.linear e r)).smulRight u) := by
  let I := ContinuousLinearMap.id ℝ L
  have eq := hp.rank_one (A := I) (B := I) hr (fun _ => rfl) ξ u
  have sub (x y : L) : ξ.smulRight (x-y) = ξ.smulRight x - ξ.smulRight y :=
    map_sub (StrongDual.smulRightL ℝ L L ξ) x y
  simp only [fluxError,_root_.sub_apply,ContinuousLinearMap.id_apply,sub,map_sub,hp.rank_one hr h]
  rw [show fderiv ℝ P (ContinuousLinearMap.id ℝ L) (ξ.smulRight (D.linear e r u)) = _
    from eq]
  abel

include H in
theorem HomologyTest.flux_bound (K M X : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∀ (ξ : L →L[ℝ] ℝ) (k u : L) (A J : L →L[ℝ] L),
      ‖ξ‖ ≤ X → ‖k‖ ≤ K → ‖A‖ ≤ M → (∀ v, D.linear e r (A v) = J (D.linear e r v)) →
      ∀ z : ℝ, ‖A - ContinuousLinearMap.id ℝ L‖ ≤ z → ‖u‖ ≤ z →
      ‖fluxError e P ξ k J (D.linear e r u)‖ ≤ C*r*(z^2 + ‖k‖*z) := by
  obtain ⟨B,hb,b⟩ := hp.d_bound M
  obtain ⟨Y,hy,y⟩ := Energy.psi_bound H K
  obtain ⟨W,hw,w⟩ := dilation_bound H
  let I := ContinuousLinearMap.id ℝ L
  let a := fderiv ℝ P I
  let U := ‖a‖ * |X| * Y * W
  let V := B * |X| * W
  have p : 0 ≤ U := by unfold U; positivity
  have q : 0 ≤ V := by unfold V; positivity
  refine ⟨U+V,add_nonneg p q,fun r hr hr' ξ k u A J hx hk ha h z haz hz => ?_⟩
  have z0 := (norm_nonneg _).trans hz
  have x := hx.trans (le_abs_self X)
  have d := w r hr hr'
  have dd := (D.linear e r).le_opNorm u |>.trans (mul_le_mul d hz (norm_nonneg _) (by positivity))
  rw [hp.split_flux hr ξ k u h]
  refine (norm_add_le _ _).trans ?_
  have e1 : ‖a (ξ.smulRight ((e.psi k - I) (D.linear e r u)))‖ ≤ U * r * (‖k‖ * z) := by
    refine (a.le_opNorm _).trans ?_
    rw [ContinuousLinearMap.norm_smulRight_apply]
    have m := ((e.psi k - I).le_opNorm (D.linear e r u)).trans
      (mul_le_mul (y k hk).2 dd (norm_nonneg _) (by positivity))
    refine (mul_le_mul_of_nonneg_left (mul_le_mul x m (norm_nonneg _) (abs_nonneg _))
      (norm_nonneg a)).trans_eq ?_
    unfold U
    ring
  have e2 : ‖(a - fderiv ℝ P A) ((ξ.comp (D.linear e r)).smulRight u)‖ ≤ V * r * z^2 := by
    refine ((a - fderiv ℝ P A).le_opNorm _).trans ?_
    rw [ContinuousLinearMap.norm_smulRight_apply,norm_sub_rev]
    have m := (b A ha).1.trans (mul_le_mul_of_nonneg_left haz hb)
    have m' := (ξ.opNorm_comp_le (D.linear e r)).trans
      (mul_le_mul x d (norm_nonneg _) (abs_nonneg _))
    refine (mul_le_mul m (mul_le_mul m' hz (norm_nonneg _) (by positivity))
      (by positivity) (by positivity)).trans_eq ?_
    unfold V
    ring
  refine (add_le_add e1 e2).trans ?_
  rw [mul_add,add_comm]
  exact add_le_add (by gcongr; exact le_add_of_nonneg_left p)
    (by gcongr; exact le_add_of_nonneg_right q)

end QINilpotent.PaperII.Cartan
