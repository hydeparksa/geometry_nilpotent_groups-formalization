module

public import QINilpotent.PaperII.Pfaffian.Flows

/-! A weight on one argument of the pairing doubles on its exterior square. The same computation treats the weight zero for a lowering. -/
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

omit [FiniteDimensional ℝ V] in
theorem square_push (A : L →L[ℝ] L) (s : ℝ)
    (b : ∀ x y z w, Q (R.omitted (A x) (A y)) (R.omitted (A z) (A w)) =
      s * Q (R.omitted x y) (R.omitted z w)) (C : Chain L 4) :
    pushChain A 4 C (R.square Q sym) = s * C (R.square Q sym) := by
  have t : (R.square Q sym).compContinuousLinearMap A = s • R.square Q sym := by
    apply ContinuousAlternatingMap.ext
    intro v
    change R.pf Q (A (v 0)) (A (v 1)) (A (v 2)) (A (v 3)) = s * R.pf Q _ _ _ _
    rw [pf,pf,b,b,b]
    ring
  rw [Homology.push_apply,t,map_smul,smul_eq_mul]

def Scales (F : Module.End ℝ L) (t : ℝ) :=
  ∀ u v b, Q (R.omitted (F u) v + R.omitted u (F v)) b = t * Q (R.omitted u v) b

theorem left_flow (M : Model H W) (p : X ∈ alg (fullGroup H.horizontal))
    (l : R.Scales Q (M.infinitesimal X) t)
    (s : ℝ) (u v : L) (b : E) :
    Q (R.omitted (extend H (flow X s) u) (extend H (flow X s) v)) b =
      Real.exp (s*t) * Q (R.omitted u v) b := by
  let B : LinearMap.BilinForm ℝ L := LinearMap.mk₂ ℝ
    (fun x y => Q (R.omitted x y) b)
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  apply form_flow M p B
  intro u v
  have z := l u v b
  rw [map_add,LinearMap.add_apply] at z
  exact z

theorem square_flow (M : Model H W) (p : X ∈ alg (fullGroup H.horizontal))
    (l : R.Scales Q (M.infinitesimal X) t)
    (s : ℝ) (C : Chain L 4) :
    pushChain (extend H (flow X s)) _ C (R.square Q sym) =
      Real.exp (s*(2*t)) * C (R.square Q sym) := by
  apply R.square_push
  intro x y z w
  rw [R.left_flow Q M p l,sym (R.omitted x y),R.left_flow Q M p l,sym (R.omitted z w),
    show s*(2*t) = s*t + s*t by ring,Real.exp_add,mul_assoc]

end Tower

end QINilpotent.PaperII.RankOne
