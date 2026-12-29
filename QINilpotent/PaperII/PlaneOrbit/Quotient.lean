module

public import QINilpotent.PaperII.PlaneOrbit.Propagation

/-! The parameter is a quotient of two linear functions of the matrix. -/
@[expose] public section
namespace QINilpotent.PaperII.RankOne
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul Cut LastLowering WallVolume NormedSpace
open scoped Submodule

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Y Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}

namespace Data
variable (d : Data M D α U) (h : Summit M D μ x)
variable {I : Type*} [Fintype I] {b : OrthonormalBasis I ℝ U}
variable {F E : Submodule ℝ V} {s t : ℝ}
variable {f : (V →L[ℝ] V) →L[ℝ] ℝ} {F' : (V →L[ℝ] V) →L[ℝ] U}

noncomputable def lead (x : V) : (V →L[ℝ] V) →L[ℝ] ℝ :=
  (innerSL ℝ x).comp (ContinuousLinearMap.apply ℝ V x)

omit [FiniteDimensional ℝ V] in
theorem lead_apply (x : V) (A : V →L[ℝ] V) : lead x A = ⟪x,A x⟫ := rfl

include h in
theorem lead_one : lead x 1 = 1 := by
  rw [lead_apply,one_apply_eq_self,real_inner_self_eq_norm_sq,h.unit,one_pow]

include h in
theorem lead_scale (a : A x = s • exp (d.lower u) x) : lead x A = s := by
  rw [lead_apply,a,real_inner_smul_right,d.exp_top h,real_inner_self_eq_norm_sq,h.unit,one_pow,mul_one]

include h in
theorem numerator (p : 0 < μ (coroot α)) :
    ∃ F : (V →L[ℝ] V) →L[ℝ] U, ∀ A u, ∀ s : ℝ, A x = s • exp (d.lower u) x → F A = s • u := by
  obtain ⟨L,hL⟩ := (d.lowerOne x).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (d.lowerOne_injective h p))
  let C := (d.tangentPlane x).starProjection.comp (ContinuousLinearMap.apply ℝ V x)
  refine ⟨L.toContinuousLinearMap.comp (C - (lead x).smulRight x),?_⟩
  intro A u s a
  change L ((d.tangentPlane x).starProjection (A x) - lead x A • x) = _
  rw [d.lead_scale h a,a,map_smul,d.projected_top h,smul_add,add_sub_cancel_left,map_smul]
  exact congrArg (s • ·) (DFunLike.congr_fun hL u)

include h in
theorem local_quotient (p : 0 < μ (coroot α)) (b : OrthonormalBasis I ℝ U) :
    ∃ F : (V →L[ℝ] V) →L[ℝ] U, ∀ᶠ A in 𝓝 1, A ∈ operators M →
      lead x A ≠ 0 ∧ push A (d.enlarged b x) = d.translated b x ((lead x A)⁻¹ • F A) := by
  obtain ⟨F,t⟩ := d.numerator h p
  refine ⟨F,?_⟩
  have n : lead x 1 ≠ 0 := (lead_one h).trans_ne one_ne_zero
  filter_upwards [d.near_enlarged h b,(lead x).continuous.continuousAt.eventually_ne n] with A r m
  intro a
  obtain ⟨u,k,s,e⟩ := r a
  refine ⟨m,?_⟩
  rw [t A u s e,← d.lead_scale h e,inv_smul_smul₀ m,k]

end Data

end QINilpotent.PaperII.RankOne
