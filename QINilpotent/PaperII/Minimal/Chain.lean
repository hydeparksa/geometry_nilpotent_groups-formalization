module

public import QINilpotent.PaperII.Differentiation.Pansu

/-! Composition and inversion of Pansu differentials. The formula
for the inverse holds at the image of every differentiation point. -/
@[expose] public section
namespace QINilpotent.PaperII
open Filter Topology NNReal

variable {G L V : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {D : Dilations G} {P : Horizontal e D V}
    {x : G} {F U : G → G} {B : G ≃ G} {K J : ℝ≥0}
    {a b : V →ₗ[ℝ] V}

theorem blockAt.unique (h : blockAt P F x a) (k : blockAt P F x b) : a = b := by
  obtain ⟨A,ha,_,la⟩ := h
  obtain ⟨U,hu,_,lu⟩ := k
  ext v
  have eq := congrArg P.p (tendsto_nhds_unique (ha (P.lift v)) (hu _))
  rwa [la,lu,Horizontal.lift,Horizontal.lift,P.proj,P.proj] at eq

theorem blockAt.translated (h : blockAt P F x a) (y z : G) :
    blockAt P (fun g => y * F (z*g)) (z⁻¹*x) a := by
  obtain ⟨A,lim,graded,lift⟩ := h
  refine ⟨A,fun u => ?_,graded,lift⟩
  simpa only [rescale,← mul_assoc z (z⁻¹*x),mul_inv_cancel_left,mul_inv_rev,
    mul_assoc,inv_mul_cancel_left] using! lim u

theorem blockAt.of_graded {A : G →* G} (graded : ∀ r : ℝ, 0 < r → ∀ u, A (D.δ r u) = D.δ r (A u))
    (lift : ∀ v, A (P.lift v) = P.lift (a v)) (x : G) : blockAt P A x a := by
  refine ⟨A,fun u => ?_,graded,lift⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [rescale,map_mul A,inv_mul_cancel_left,graded r hr,MulEquiv.symm_apply_apply]

theorem inverse_graded {A : G ≃* G}
    (graded : ∀ r : ℝ, 0 < r → ∀ u, A (D.δ r u) = D.δ r (A u))
    (r : ℝ) (hr : 0 < r) (u : G) : A.symm (D.δ r u) = D.δ r (A.symm u) := by
  apply A.injective
  rw [A.apply_symm_apply,graded r hr,A.apply_symm_apply]

theorem inverse_lift {A : G ≃* G} {a : V ≃ₗ[ℝ] V}
    (lift : ∀ v, A (P.lift v) = P.lift (a v)) (v : V) :
    A.symm (P.lift v) = P.lift (a.symm v) := by
  apply A.injective
  rw [A.apply_symm_apply,lift,a.apply_symm_apply]

variable [IsIsometricSMul G G]

theorem limitAt.comp {A C : G → G} (hu : limitAt D U (F x) C) (hf : limitAt D F x A)
    (lip : LipschitzWith K U) : limitAt D (U ∘ F) x (C ∘ A) := by
  intro u
  have t := rescale_variable (r := id) lip (eventually_mem_nhdsWithin : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r)
    (hu (A u)) (hf u)
  simpa only [rescale,id,Function.comp_apply,MulEquiv.apply_symm_apply,mul_inv_cancel_left] using! t

theorem blockAt.comp (hu : blockAt P U (F x) b) (hf : blockAt P F x a)
    (lip : LipschitzWith K U) : blockAt P (U ∘ F) x (b.comp a) := by
  obtain ⟨A,lim,gr,la⟩ := hf
  obtain ⟨C,lim',gr',lb⟩ := hu
  exact ⟨C.comp A,lim'.comp lim lip,
    fun r hr u => by rw [MonoidHom.comp_apply,gr r hr,gr' r hr]; rfl,
    fun v => by rw [MonoidHom.comp_apply,la,lb]; rfl⟩

theorem limitAt.symm {A : G ≃* G} (h : limitAt D B x A) (hi : LipschitzWith J B.symm) :
    limitAt D B.symm (B x) A.symm := by
  intro y
  have t := h (A.symm y)
  rw [MulEquiv.apply_symm_apply] at t
  have bound := (tendsto_iff_dist_tendsto_zero.mp t).const_mul (J : ℝ)
  rw [mul_zero] at bound
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ bound
  filter_upwards [self_mem_nhdsWithin] with r hr
  have le := (rescale_lip D hi (B x) (show 0 < r from hr)).dist_le_mul
    (rescale D B x r (A.symm y)) y
  rwa [rescale_inv,dist_comm (A.symm y)] at le

theorem blockAt.symm [LocallyCompactSpace G] {a : V ≃ₗ[ℝ] V}
    (h : blockAt P B x a.toLinearMap) (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm) :
    blockAt P B.symm (B x) a.symm.toLinearMap := by
  obtain ⟨A,lim,gr,lift⟩ := h
  let T := MulEquiv.ofBijective A (lim.bijective hf hi)
  exact ⟨T.symm.toMonoidHom,limitAt.symm (A := T) lim hi,inverse_graded (A := T) gr,
    inverse_lift (A := T) (a := a) lift⟩

end QINilpotent.PaperII
