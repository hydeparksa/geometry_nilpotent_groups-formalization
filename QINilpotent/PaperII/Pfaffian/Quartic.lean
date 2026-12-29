module

public import QINilpotent.PaperII.Pfaffian.Cycles

/-! A non-zero pairing of two omitted brackets detects the quartic cycle. The test only involves the two end layers. -/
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

def Detected : Prop :=
  ∃ C : Chain L 4, C ∈ grade e D (2*(m+2)) 4 ∧ Cycle e C ∧ C (R.square Q sym) ≠ 0

theorem evaluate (x y z w : L) : four x y z w (R.square Q sym) = R.pf Q x y z w := rfl

theorem quartic_witness (ha : a ∈ P.P) (hb : b ∈ P.P)
    (hz : z₀ ∈ P.part ((m:ℤ)+1)) (hw : z₁ ∈ P.part ((m:ℤ)+1))
    (p : ⁅a,b⁆ = 0) (k : ⁅a,z₁⁆ = 0)
    (q : Q ⁅a,z₀⁆ ⁅b,z₁⁆ ≠ 0) : R.Detected Q sym := by
  have two := R.last.third
  obtain ⟨x,g⟩ := R.lift (j := 0) (by omega) (a := a) (by simpa using ha)
  obtain ⟨y,h⟩ := R.lift (j := 0) (by omega) (a := b) (by simpa using hb)
  obtain ⟨z,l⟩ := R.lift le_rfl hz
  obtain ⟨w,r⟩ := R.lift le_rfl hw
  have v := R.bracket g h
  rw [p] at v
  have xy : e.ad x y = 0 := R.unique v (R.joint _).zero_mem
  refine ⟨four x y z w,?_,quartic_cycle H _ _ _ _ xy (R.kill (R.second l)) (R.kill (R.second r)),?_⟩
  · rw [show 2*(m+2) = 0+0+m+m+4 by omega]
    exact four_grade H (R.second g) (R.second h) (R.second l) (R.second r)
  rw [R.evaluate,pf,R.off (by omega) (R.second g) (R.second h),
    R.value (by omega) g l,R.value (by omega) h r,R.value (by omega) g r,k,
    map_zero,LinearMap.zero_apply,LinearMap.zero_apply,add_zero,zero_sub]
  exact neg_ne_zero.mpr q

end Tower

end QINilpotent.PaperII.RankOne
