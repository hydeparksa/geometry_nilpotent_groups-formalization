module

public import QINilpotent.PaperII.Spherical.Adjoint

/-! For even length the endpoint comparison is a symmetric involution. -/
@[expose] public section
namespace QINilpotent.PaperII.Spherical
open Module Set
open Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne
open scoped Submodule
open SymbolLoss
open Images

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Z J J' K : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {Y : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {S I : Set (T →ₗ[ℝ] ℝ)}
    {E F : Submodule ℝ V} {H : T} {t s : ℝ}

namespace Context
variable (d : Context M Y μ α x)
include d

theorem scalar_one (h : ∃ t : ℝ, A = t • 1) (a : ⟪x,A x⟫ = 1) (v : V) : A v = v := by
  obtain ⟨t,rfl⟩ := h
  change ⟪x,t • x⟫ = 1 at a
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq,d.unit,one_pow,mul_one] at a
  change t • v = v
  rw [a,one_smul]

theorem reversal (m : μ (coroot α) = 2 * (k : ℝ)) :
    ∃ J : V →L[ℝ] V, Reversal M J ∧ J x ∈ hSpace T (mirror α μ) := by
  obtain ⟨X,u⟩ := unit_exists d.pos
  have e : μ (coroot α) = (↑(2*k : ℕ) : ℝ) := by push_cast; exact m
  obtain ⟨a,n⟩ := d.last u e
  let v := (X^(2*k)) x
  let t := ‖v‖⁻¹
  have b : ‖t • v‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by unfold t; positivity)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr n)
  obtain ⟨J,c,h⟩ := d.contrary (Submodule.smul_mem _ t a)
  have f : ⟪J x,J x⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq,c,b,one_pow]
  have r : ⟪x,J (J x)⟫ = 1 := by
    rw [c,map_smul,real_inner_smul_right,h.power (d.low u.1),Even.neg_one_pow (even_two_mul _),
      one_mul,← real_inner_smul_left]
    exact (congrArg (fun w => ⟪w,J x⟫) c.symm).trans f
  have g : ⟪x,(J† * J) x⟫ = 1 := by
    rw [mul_apply_eq_comp,ContinuousLinearMap.adjoint_inner_right,f]
  have p := d.scalar_one (h.scalar d h) r
  have q := d.scalar_one (h.scalar d h.adj) g
  refine ⟨J,⟨?_,p,h⟩,by rw [c]; exact Submodule.smul_mem _ t a⟩
  ext w
  have l := q (J w)
  change (J†) (J (J w)) = J w at l
  have s : J (J w) = w := p w
  rwa [s] at l

end Context

end QINilpotent.PaperII.Spherical
