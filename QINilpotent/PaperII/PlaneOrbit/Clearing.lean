module

public import QINilpotent.PaperII.PlaneOrbit.Nilpotent

/-! Homogenising the exponential eliminates the exceptional hyperplane from analytic continuation. -/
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
variable [FiniteDimensional ℝ U] {f : (V →L[ℝ] V) →L[ℝ] ℝ} {F' : (V →L[ℝ] V) →L[ℝ] U}

noncomputable def cleared (n : ℕ) (f : (V →L[ℝ] V) →L[ℝ] ℝ)
    (F : (V →L[ℝ] V) →L[ℝ] U) (A : V →L[ℝ] V) :=
  ∑ k ∈ Finset.range n, (k.factorial:ℝ)⁻¹ • ((f A)^(n-k) • (d.lower (F A))^k)

theorem cleared_analytic (n : ℕ) (f : (V →L[ℝ] V) →L[ℝ] ℝ)
    (F : (V →L[ℝ] V) →L[ℝ] U) : AnalyticOnNhd ℝ (d.cleared n f F) univ := by
  intro A _
  let g (k : ℕ) (B : V →L[ℝ] V) :=
    (k.factorial:ℝ)⁻¹ • ((f B)^(n-k) • (d.lower (F B))^k)
  have e : d.cleared n f F = ∑ k ∈ Finset.range n, g k := by
    funext B
    rw [Finset.sum_apply]
    rfl
  rw [e]
  apply Finset.analyticAt_sum
  intro k _
  have j := (d.lower.toContinuousLinearMap.comp F).analyticAt A
  have c : AnalyticAt ℝ (fun _ : V →L[ℝ] V => (k.factorial:ℝ)⁻¹) A := analyticAt_const
  exact c.smul (((f.analyticAt A).fun_pow (n-k)).smul (j.fun_pow k))

omit [FiniteDimensional ℝ U] in
theorem cleared_eval (r : ‖(coroot α).val‖ < (n:ℝ)) (m : f A ≠ 0) :
    d.cleared n f F' A = (f A)^n • exp (d.lower ((f A)⁻¹ • F' A)) := by
  rw [cleared,d.truncate r,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k a
  have t := (Finset.mem_range.mp a).le
  rw [map_smul,smul_pow,smul_comm ((f A)^n),smul_smul ((f A)^n),inv_pow,
    show (f A)^n * ((f A)^k)⁻¹ = (f A)^(n-k) by
      conv_lhs => lhs; rw [← Nat.sub_add_cancel t,pow_add]
      rw [mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ m),mul_one]]

end Data

end QINilpotent.PaperII.RankOne
