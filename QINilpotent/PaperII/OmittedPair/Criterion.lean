module

public import QINilpotent.PaperII.OmittedPair.Weights

/-! Reduction to two elementary matrix evaluations, one for each parity of the omitted degree. -/
@[expose] public section
namespace QINilpotent.PaperII.RankOne
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul Cut LastLowering WallVolume

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {a₀ : V ≃ₗ[ℝ] V} {A B : L →L[ℝ] L} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {N : Submodule ℝ L}
    {U W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L} {ρ : Rep (fullGroup H.horizontal) W}
    {z : W}
    {C : Chain L n} {m : ℕ} {a₁ a₂ a₃ : U}
    {I : Type*} [Fintype I] {b₁ : OrthonormalBasis I ℝ U}
    {E : Type*} [LieRing E] [LieAlgebra ℝ E] {P : PeriodicModel.Pair ℝ E}
    {a b d₀ : E} {w₀ w₁ w₂ : L} {φ : P.P →ₗ[ℝ] L}
    {x₀ x₁ x₂ x₃ x₄ : L} {C₀ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    {F : E →ₗ⁅ℝ⁆ E} {ξ : I → E}
namespace Tower
variable {f : Frame P U r} {d : Data (fullGroup H.horizontal) Y α U}
    {h : Summit (fullGroup H.horizontal) Y μ x} {g : μ (coroot α) = r}

def Detects (R : Tower H P m) (a : E) :=
  ∀ (Q : LinearMap.BilinForm ℝ E) (sym : ∀ a b, Q a b = Q b a), Q a a ≠ 0 → R.Detected Q sym

theorem both [FiniteDimensional ℝ U] {R : Tower H P m} (l : R.On f d h g)
    (p : Opposite f b) (c : Changes f d μ b) (u : ‖a₁‖ = 1)
    (even : Even (m:ℤ) → R.Detects (f.R a₁)) (odd : ¬ Even (m:ℤ) → R.Detects f.p) :
    positiveTest H (fullGroup H.horizontal) := by
  by_cases a : Even (m:ℤ)
  · let w := stdOrthonormalBasis ℝ U
    exact test l (p.transverse w m) (c.lowers w) (even a _ _ (p.transverse_live w u))
  exact test l (p.scalar m) c.opposite (odd a _ _ p.scalar_live)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ L] in
theorem nonzero_pair {Q : LinearMap.BilinForm ℝ E} (p : Q a a ≠ 0) {t s : ℝ}
    (l : b = t • a) (r : d₀ = s • a) (n : t ≠ 0) (m : s ≠ 0) : Q b d₀ ≠ 0 := by
  rw [l,r,map_smul Q,LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul]
  exact mul_ne_zero n (mul_ne_zero m p)

end Tower

end QINilpotent.PaperII.RankOne
