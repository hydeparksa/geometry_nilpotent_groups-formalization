module

public import QINilpotent.PaperII.Pfaffian.Boundary
public import QINilpotent.PaperII.Pfaffian.Closed

/-! The two four-cycles. In the vector model the two decomposable chains have exactly the same boundary. In the quartic model a single decomposable chain suffices. -/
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

omit [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ L] in
theorem swap_three (a : Form L 3) (x y z : L) : a ![y,x,z] = -a ![x,y,z] := by
  rw [show ![y,x,z] = ![x,y,z] ∘ Equiv.swap (0 : Fin 3) 1 from by
    funext j; fin_cases j <;> rfl]
  exact a.toAlternatingMap.map_swap _ (by decide)

theorem quartic_cycle (H : Stratified e D i c) (x y z w : L)
    (p : e.ad x y = 0) (q : ∀ a, e.ad a z = 0) (r : ∀ a, e.ad a w = 0) :
    Cycle e (four x y z w) := by
  intro a
  have t (u v : L) : a ![0,u,v] = 0 := a.map_coord_zero 0 rfl
  rw [four_boundary H]
  simp only [p,q,r,t,neg_zero,add_zero,sub_zero]

theorem vector_cycle (H : Stratified e D i c) (x y r w t z : L)
    (p : e.ad x y = r) (q : e.ad x w = t) (b : e.ad x r = 0)
    (k : e.ad r w = 0) (ht : ∀ a, e.ad a t = 0) (hz : ∀ a, e.ad a z = 0) :
    Cycle e (four x y t z - four x r w z) := by
  intro a
  have n (u v : L) : a ![0,u,v] = 0 := a.map_coord_zero 0 rfl
  rw [sub_apply,four_boundary H,four_boundary H]
  simp only [p,q,b,k,ht,hz,n,swap_three a t r z,neg_zero,add_zero,zero_add,sub_zero,neg_neg,sub_self]

theorem four_grade (H : Stratified e D i c) (a : x₀ ∈ stratum e i j) (b : x₁ ∈ stratum e i k)
    (c : x₂ ∈ stratum e i n) (d : x₃ ∈ stratum e i s) :
    four x₀ x₁ x₂ x₃ ∈ grade e D (j+k+n+s+4) 4 := by
  intro r p
  change pushChain (D.linear e r) 4 (insertAt 3 x₀ (triple x₁ x₂ x₃)) =
    r^(j+k+n+s+4) • insertAt 3 x₀ (triple x₁ x₂ x₃)
  rw [push_insert,triple_push,H.weight a p,H.weight b p,H.weight c p,H.weight d p,
    insert_scale,triple_scale,map_smul,smul_smul,← pow_add,← pow_add,← pow_add]
  rw [show j+1+(k+1+(n+1)+(s+1)) = j+k+n+s+4 by omega]

end QINilpotent.PaperII.RankOne
