module

public import QINilpotent.PaperII.Retract.Strata
public import QINilpotent.PaperII.Coercivity.Growth

/-! The representation-theoretic data of a homogeneous class carried
by a horizontal subspace. Only the compact stabiliser must fix it.
An infinitesimal scalar on the subspace acts with its weight as factor. -/
@[expose] public section
namespace QINilpotent.PaperII.Face
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Representation Forms Homology Euler Stratified Retract Detection Coercivity
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W]
    {G H : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {ρ : Rep G W} {v w : W} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ}
    {E F : Submodule ℝ V} {u : W} {S R : Set (T →ₗ[ℝ] ℝ)} {r s : ℝ} {Y₀ Z : T} {j : ℕ}

structure Carried (ρ : Rep G W) (H : Subgroup (V ≃ₗ[ℝ] V)) (E : Submodule ℝ V)
    (j : ℕ) (u : W) : Prop where
  live : u ≠ 0
  positive : 0 < j
  fixed : ∀ ⦃k⦄, k ∈ operators (K H) → k ∈ preserving E → ρ.act k u = u
  scales : ∀ ⦃X r⦄, X ∈ alg G → (∀ x ∈ E, X x = r • x) → ρ.d X u = ((j:ℝ)*r) • u

theorem scalar_derivative (ρ : Rep G W) (X : V →L[ℝ] V) (u : W)
    (h : ∀ s, ρ.act (flow X s) u = Real.exp (s*r)^j • u) :
    ρ.d X u = ((j:ℝ)*r) • u := by
  have eq (s : ℝ) : ρ.act (flow X s) u = Real.exp (s*((j:ℝ)*r)) • u := by
    rw [h,show s*((j:ℝ)*r) = (j:ℝ)*(s*r) by ring,Real.exp_natCast_mul]
  have d := vector_deriv ρ X u
  simp_rw [eq] at d
  have v := (((hasDerivAt_id' (0:ℝ)).mul_const ((j:ℝ)*r)).exp).smul_const u
  simpa using d.unique v

theorem Carried.zero (h : Carried ρ H E j u) (x : X ∈ alg G) (a : ∀ y ∈ E, X y = 0) :
    ρ.d X u = 0 := by
  simpa using h.scales (r:=0) x (by simpa using a)

theorem Carried.skew (h : Carried ρ H E j u) (hg : ClosedGroup G) (i : Intermediate G H)
    (x : X ∈ alg (K G)) (v : X ∈ preserving E) : ρ.d X u = 0 :=
  kills_of_constant fun s => h.fixed (i.orthogonal.includes (hg.closed_K.line_principal x s))
    (preserves_flow v s)

end QINilpotent.PaperII.Face
