module

public import QINilpotent.PaperII.MatrixGroup.Closed
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! The tangent space of a closed matrix group. Taking logarithms
near the identity reduces the product limit to the definition of the derivative. -/
@[expose] public section
namespace QINilpotent.PaperII.MatrixGroup
open Module Filter Topology Set Metric Variation Adapted
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}

open NormedSpace

theorem exp_strict : HasStrictFDerivAt exp
    (ContinuousLinearEquiv.refl ℝ (V →L[ℝ] V) : (V →L[ℝ] V) →L[ℝ] (V →L[ℝ] V)) 0 :=
  hasStrictFDerivAt_exp_zero

theorem ClosedGroup.tangent_exp (hg : ClosedGroup G) {f : ℝ → V →L[ℝ] V}
    (h : ∀ᶠ t in 𝓝 0, f t ∈ operators G) (z : f 0 = 1) (d : HasDerivAt f X 0) :
    exp X ∈ operators G := by
  let := NormedAlgebra.restrictScalars ℚ ℝ (V →L[ℝ] V)
  let e := ContinuousLinearEquiv.refl ℝ (V →L[ℝ] V)
  let l := HasStrictFDerivAt.localInverse exp e 0 exp_strict
  have eq : f 0 = exp 0 := z.trans exp_zero.symm
  have l0 : l (f 0) = 0 := by
    rw [eq]
    exact exp_strict.localInverse_apply_image
  have dl : HasFDerivAt l (e.symm : (V →L[ℝ] V) →L[ℝ] (V →L[ℝ] V)) (f 0) := by
    rw [eq]
    exact exp_strict.to_localInverse.hasFDerivAt
  have dx : HasDerivAt (l ∘ f) X 0 := dl.comp_hasDerivAt 0 d
  have a := tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have b := dx.tendsto_slope_zero_right.comp a
  simp only [Function.comp_def,zero_add,l0,sub_zero,inv_inv] at b
  apply hg.limit ((exp_continuous.tendsto X).comp b) _ (by
    simpa only [flow,one_smul] using flow_det X 1)
  have he : ∀ᶠ t in 𝓝 0, exp (l (f t)) = f t :=
    d.continuousAt.eventually (by rw [eq]; exact exp_strict.eventually_right_inverse)
  filter_upwards [(a.mono_right nhdsWithin_le_nhds).eventually h,
    (a.mono_right nhdsWithin_le_nhds).eventually he] with n hn en
  simp only [Function.comp_def] at hn en ⊢
  rw [Nat.cast_smul_eq_nsmul,exp_nsmul,en]
  exact powers_mem hn n

theorem ClosedGroup.tangent_flow (hg : ClosedGroup G) {f : ℝ → V →L[ℝ] V}
    (h : ∀ᶠ t in 𝓝 0, f t ∈ operators G) (z : f 0 = 1) (d : HasDerivAt f X 0)
    (s : ℝ) : flow X s ∈ operators G := by
  have a : HasDerivAt (fun t => s*t) s 0 := by
    simpa only [mul_one] using (hasDerivAt_id' (0 : ℝ)).const_mul s
  have b : HasDerivAt f X (s * 0) := by rw [mul_zero]; exact d
  have m : Tendsto (fun t => s*t) (𝓝 0) (𝓝 0) := by simpa using a.continuousAt.tendsto
  exact hg.tangent_exp (f := f ∘ (fun t => s*t)) (m.eventually h)
    (by simp only [Function.comp_apply,mul_zero,z]) (b.scomp 0 a)

/-- The Lie algebra of the horizontal group, inside all endomorphisms. -/
def alg (G : Subgroup (V ≃ₗ[ℝ] V)) : Submodule ℝ (V →L[ℝ] V) :=
  Submodule.span ℝ {X | ∀ t : ℝ, flow X t ∈ operators G}

theorem mem_alg (h : ∀ t : ℝ, flow X t ∈ operators G) : X ∈ alg G :=
  Submodule.subset_span h

theorem ClosedGroup.tangent (hg : ClosedGroup G) {f : ℝ → V →L[ℝ] V}
    (h : ∀ᶠ t in 𝓝 0, f t ∈ operators G) (z : f 0 = 1) (d : HasDerivAt f X 0) :
    X ∈ alg G := mem_alg (hg.tangent_flow h z d)

theorem ClosedGroup.line (hg : ClosedGroup G) (h : X ∈ alg G) (t : ℝ) :
    flow X t ∈ operators G := by
  unfold alg at h
  induction h using Submodule.span_induction generalizing t with
  | mem Y h => exact h t
  | zero => rw [flow,smul_zero,exp_zero]; exact one_mem G
  | smul r Y _ h => rw [flow,smul_smul]; exact h _
  | add X Y _ _ h k =>
    have d := (flow_deriv_zero X).mul (flow_deriv_zero Y)
    rw [flow_unit,flow_unit,mul_one,one_mul] at d
    exact hg.tangent_flow (.of_forall fun s => operators_mul (h s) (k s))
      (by rw [flow_unit,flow_unit,mul_one]) d t

theorem ClosedGroup.exp_mem (hg : ClosedGroup G) (h : X ∈ alg G) : exp X ∈ operators G := by
  simpa only [flow,one_smul] using hg.line h 1

end QINilpotent.PaperII.MatrixGroup
