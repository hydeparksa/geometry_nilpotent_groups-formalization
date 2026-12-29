module

public import QINilpotent.PaperII.SymbolLossIdeal.Lift

/-! Vectors as one-chains and the first boundary, including the sign convention for a bracket. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolLoss
open SymbolTest
open Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped RealInnerProductSpace InnerProduct ContDiff

universe uv
variable {G L : Type*} {V : Type uv} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β δ κ : T →ₗ[ℝ] ℝ}
    {n j k r q : ℕ} {u v : V} {x y : L} {C : Chain L n} {B : Chain L (n+1)}
    {b₁ : V ≃ₗ[ℝ] V} {A₁ : L →L[ℝ] L}
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {r s : M} {w : M →ₗ[ℝ] ℂ} {S : Submodule ℂ (M →ₗ[ℝ] ℂ)}
    {R : Cohomology H 1 q M} {d : Line Y μ}
    {X U : V →L[ℝ] V} {B₂ : Chain L 2}
    {C₁ : Chain L 1} {C₃ : Chain L 3}
    {ξ : L →L[ℝ] ℝ}

noncomputable def point : L →ₗ[ℝ] Chain L 1 where
  toFun x := insertAt 0 x (simple ![])
  map_add' x y := insert_add x y _
  map_smul' t x := insert_scale t x _

theorem point_eq (x : L) : point x = simple ![x] := rfl

theorem point_apply (x : L) (a : Form L 1) : point x a = a ![x] := rfl

theorem point_push (A : L →L[ℝ] L) (x : L) : pushChain A _ (point x) = point (A x) := by
  have eq : A ∘ ![x] = ![A x] := funext fun j => by fin_cases j; rfl
  exact congrArg Forms.simple eq

theorem point_cap (ξ : L →L[ℝ] ℝ) (x : L) : cap ξ 0 (point x) = ξ x • simple ![] :=
  cap_zero ξ x _

theorem point_letter (b : Letter H μ j δ x) : Pure H μ (j+1) δ (point x) := by
  simpa only [add_zero] using! (pure_zero H μ ![]).insert b

noncomputable def pair : L →ₗ[ℝ] L →ₗ[ℝ] Chain L 2 where
  toFun x := (insertAt 1 x).comp point
  map_add' x y := LinearMap.ext fun _ => insert_add x y _
  map_smul' t x := LinearMap.ext fun _ => insert_scale t x _

theorem pair_eq (x y : L) : pair x y = simple ![x,y] := rfl

theorem pair_insert (x y : L) : pair x y = insertAt 1 x (point y) := rfl

theorem pair_swap (x y : L) : pair x y = (-1:ℝ) • pair y x := by
  rw [← negative]
  exact insert_swap x y (simple ![])

theorem pair_zero (x : L) : pair x x = 0 := insert_twice x (simple ![])

theorem pair_push (A : L →L[ℝ] L) (x y : L) : pushChain A _ (pair x y) = pair (A x) (A y) := by
  rw [pair_insert,push_insert,point_push,pair_insert]

theorem pair_cap (ξ : L →L[ℝ] ℝ) (x y : L) : cap ξ 1 (pair x y) =
    ξ x • point y + (-1:ℝ) • (ξ y • point x) := by
  rw [pair_insert,cap_insert,difference,point_cap,map_smul]
  rfl

omit [FiniteDimensional ℝ V] in
theorem pair_boundary (H : Stratified e D i c) (x y : L) :
    boundaryMap H 1 (pair x y) = (-1:ℝ) • point (e.ad x y) := by
  apply ContinuousLinearMap.ext
  intro b
  rw [boundary_apply,pair_eq,simple_apply,ce_apply H,terms,Fin.sum_univ_one,
    show Finset.Ici (0 : Fin 1) = Finset.univ by decide,Fin.sum_univ_one]
  change -((-1 : ℤ)^(0+0) • b (Matrix.vecCons (e.ad x y) _)) = (-1:ℝ) * b ![e.ad x y]
  rw [Nat.zero_add,pow_zero,one_smul,neg_one_mul]
  congr 3

end SymbolLoss

end QINilpotent.PaperII
