module

public import QINilpotent.PaperII.Strings.Commutators

/-! The string identity mult:string, integrality at the
top and the divided power isometry. -/
@[expose] public section
namespace QINilpotent.PaperII.Strings
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}

theorem UnitLowering.string (u : UnitLowering G α X) (c : Chamber G D) (h : α ≠ 0)
    (w : (coroot α).val x = q • x) (z : (X†) x = 0) (k : ℕ) :
    (X†) ((X ^ (k+1)) x) = ((k+1 : ℝ) * (q-k)) • (X ^ k) x := by
  simpa only [← ContinuousLinearMap.toLinearMap_pow] using! (u.horizontal c h).string (u := x) w z k

theorem UnitLowering.length (u : UnitLowering G α X) (c : Chamber G D) (h : α ≠ 0)
    (w : (coroot α).val x = q • x) (z : (X†) x = 0) (m : x ≠ 0) :
    ∃ k : ℕ, q = k ∧ (X ^ k) x ≠ 0 ∧ (X ^ (k+1)) x = 0 := by
  simpa only [← ContinuousLinearMap.toLinearMap_pow] using! (u.horizontal c h).top (u := x) w z m

theorem UnitLowering.inner (u : UnitLowering G α X) (c : Chamber G D) (h : α ≠ 0)
    (w : (coroot α).val y = (n : ℝ) • y) (z : (X†) y = 0) (x : V) :
    ⟪(n.factorial : ℝ)⁻¹ • (X ^ n) x,(n.factorial : ℝ)⁻¹ • (X ^ n) y⟫ = ⟪x,y⟫ := by
  have eq : ⟪(X ^ n) x,(X ^ n) y⟫ = (n.factorial : ℝ)^2 * ⟪x,y⟫ := by
    simpa only [← ContinuousLinearMap.toLinearMap_pow] using!
      (u.horizontal c h).endpoint (fun v => (innerSL ℝ v).toLinearMap)
        (fun a b => (ContinuousLinearMap.adjoint_inner_right X a b).symm) (v := y) w z x
  rw [real_inner_smul_left,real_inner_smul_right,eq,← mul_assoc,← pow_two,inv_pow,
    inv_mul_cancel_left₀ (by positivity)]

theorem UnitLowering.isometric (u : UnitLowering G α X) (c : Chamber G D) (h : α ≠ 0)
    (wx : (coroot α).val x = (n : ℝ) • x) (zx : (X†) x = 0)
    (wy : (coroot α).val y = (n : ℝ) • y) (zy : (X†) y = 0) :
    dist ((n.factorial : ℝ)⁻¹ • (X ^ n) x) ((n.factorial : ℝ)⁻¹ • (X ^ n) y) = dist x y := by
  rw [dist_eq_norm,dist_eq_norm,← smul_sub,← map_sub]
  have w : (coroot α).val (x-y) = (n : ℝ) • (x-y) := by rw [map_sub,wx,wy,smul_sub]
  have z : (X†) (x-y) = 0 := by rw [map_sub,zx,zy,sub_zero]
  have e := u.inner c h w z (x-y)
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at e
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e

theorem UnitLowering.endpoint_frob (u : UnitLowering G α X) (c : Chamber G D) (h : α ≠ 0)
    (w : br (coroot α).val Y = (n : ℝ) • Y) (z : br (X†) Y = 0) (Z : V →L[ℝ] V) :
    frob ((br X ^ n) Z) ((br X ^ n) Y) = (n.factorial : ℝ)^2 * frob Z Y :=
  (u.commutator c h).endpoint (fun A => frob A) (frob_br X) w z Z

end QINilpotent.PaperII.Strings
