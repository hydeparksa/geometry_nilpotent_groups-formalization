module

public import QINilpotent.PaperII.Pfaffian.Quartic

/-! The two omitted evaluations combine with the same sign after subtraction. -/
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
    {p : Fin s → L} {w : Fin s → ℝ} {N : Submodule ℝ L}
    {U W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L} {ρ : Rep (fullGroup H.horizontal) W}
    {z : W}
    {C : Chain L n} {m : ℕ} {a₁ a₂ a₃ : U}
    {I : Type*} [Fintype I] {b₁ : OrthonormalBasis I ℝ U}
    {E : Type*} [LieRing E] [LieAlgebra ℝ E] {P : PeriodicModel.Pair ℝ E}
    {a b d₀ : E} {w₀ w₁ w₂ : L} {φ : P.P →ₗ[ℝ] L}
    {x₀ x₁ x₂ x₃ x₄ : L} {C₀ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
namespace Tower
variable (R : Tower H P m)
    (Q : LinearMap.BilinForm ℝ E) (sym : ∀ a b, Q a b = Q b a)
omit [FiniteDimensional ℝ V]
variable {z₀ z₁ : E}

theorem difference {x y z w t₀ r₀ : L} (g : (a,x) ∈ R.joint 0) (h : (b,y) ∈ R.joint 0)
    (u : (⁅a,b⁆,r₀) ∈ R.joint 1) (r : (z₀,w) ∈ R.joint (m-1))
    (v : (⁅a,z₀⁆,t₀) ∈ R.joint m) (l : (z₁,z) ∈ R.joint m)
    (k : ⁅a,⁅a,z₀⁆⁆ = 0) (j : ⁅b,z₀⁆ = 0)
    (q : Q ⁅a,z₁⁆ ⁅⁅a,b⁆,z₀⁆ ≠ 0) :
    (four x y t₀ z - four x r₀ w z) (R.square Q sym) ≠ 0 := by
  have two := R.last.third
  have f : ⁅b,⁅a,z₀⁆⁆ = -⁅⁅a,b⁆,z₀⁆ := by
    have e := leibniz_lie a b z₀
    rw [j,lie_zero] at e
    exact eq_neg_of_add_eq_zero_right e.symm
  rw [sub_apply,R.evaluate,R.evaluate,pf,pf,R.off (by omega) (R.second g) (R.second h),
    R.off (by omega) (R.second g) (R.second u),R.off (by omega) (R.second g) (R.second r),
    R.value (by omega) g v,k,R.value (by omega) g l,R.value (by omega) h v,f,
    R.value (by omega) u r]
  simp only [map_zero,LinearMap.zero_apply,sub_zero,zero_add,map_neg]
  exact sub_ne_zero.mpr (fun e => q (self_eq_neg.mp e.symm))

end Tower

end QINilpotent.PaperII.RankOne
