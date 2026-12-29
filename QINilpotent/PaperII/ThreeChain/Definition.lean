module

public import QINilpotent.PaperII.RankString.Four

/-! The three-chain and its bracket contraction. Both use the same orthonormal pairing. -/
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
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {a : V ≃ₗ[ℝ] V} {A B : L →L[ℝ] L} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {p : Fin s → L} {w : Fin s → ℝ} {N : Submodule ℝ L}
    {U W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L} {ρ : Rep (fullGroup H.horizontal) W}
    {z : W}
    {C : Chain L n} {l m : ℕ} {a₁ a₂ a₃ : U}
    {I : Type*} [Fintype I] {b : OrthonormalBasis I ℝ U}
    {F₁ F₂ F₃ : U →ₗ[ℝ] L} {z₁ z₂ z₃ : L} {ξ η ζ : L →L[ℝ] ℝ}

noncomputable def triple (z y w : L) : Chain L 3 :=
  insertAt 2 z (insertAt 1 y (insertAt 0 w (WallClass.empty L)))

theorem triple_apply (z y w : L) (a : Form L 3) : triple z y w a = a ![z,y,w] := rfl

noncomputable def three (b : OrthonormalBasis I ℝ U) (z : L) (F₁ F₂ : U →ₗ[ℝ] L) :=
  ∑ r, triple z (F₁ (b r)) (F₂ (b r))

noncomputable def bracketSum (e : ExpChart G L) (b : OrthonormalBasis I ℝ U)
    (F₁ F₂ : U →ₗ[ℝ] L) := ∑ r, e.ad (F₁ (b r)) (F₂ (b r))

noncomputable def slots (z : L) : L →ₗ[ℝ] L →ₗ[ℝ] Chain L 3 where
  toFun y := {
    toFun := triple z y
    map_add' u v := by rw [triple,insert_add,map_add,map_add]; rfl
    map_smul' t v := by rw [triple,insert_scale,map_smul,map_smul]; rfl }
  map_add' y w := by
    apply LinearMap.ext
    intro v
    change triple z (y+w) v = triple z y v + triple z w v
    unfold triple
    rw [insert_add,map_add]
  map_smul' t y := by
    apply LinearMap.ext
    intro v
    change triple z (t • y) v = t • triple z y v
    unfold triple
    rw [insert_scale,map_smul]

theorem triple_push (A : L →L[ℝ] L) (z y w : L) :
    pushChain A _ (triple z y w) = triple (A z) (A y) (A w) := by
  rw [triple,push_insert,push_insert,push_insert,WallClass.empty_fixed]
  rfl

theorem triple_scale (z y w : L) (r s t : ℝ) :
    triple (r • z) (s • y) (t • w) = (r*s*t) • triple z y w := by
  simp only [triple,insert_scale,map_smul,smul_smul,mul_comm,mul_left_comm]

end QINilpotent.PaperII.RankOne
