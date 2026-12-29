module

public import QINilpotent.PaperII.SymbolTestWeight.Bigrading
public import Mathlib.Algebra.Lie.Basic

/-! The two descent criteria for Lie presentations used after the loss theorem. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolLoss
open SymbolTest
open Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β δ κ : T →ₗ[ℝ] ℝ}
    {n j k r q : ℕ} {u v : V} {x y : L} {C : Chain L n} {B : Chain L (n+1)}
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L}
variable {W : Type*} [LieRing W] [LieAlgebra ℝ W] [FiniteDimensional ℝ W]
    {f : V →ₗ[ℝ] W}

def Acts (f : V →ₗ[ℝ] W) (X : V →L[ℝ] V) (A : End ℝ W) :=
  (∀ u v, A ⁅u,v⁆ = ⁅A u,v⁆ + ⁅u,A v⁆) ∧ ∀ v, A (f v) = f (X v)

structure Target (H : Stratified e D i c) (f : V →ₗ[ℝ] W) : Prop where
  action : ∀ X ∈ derived (alg (fullGroup H.horizontal)), ∃ A : End ℝ W, Acts f X A
  separates : ∀ w, (∀ X ∈ derived (alg (fullGroup H.horizontal)),
    ∀ A : End ℝ W, Acts f X A → A w = 0) → w = 0

def Extends (_H : Stratified e D i c) (f : V →ₗ[ℝ] W) :=
  ∃ F : L →ₗ[ℝ] W, F.comp i = f ∧ ∀ u v, F (e.ad u v) = ⁅F u,F v⁆

def Quadratic (H : Stratified e D i c) (Y : T) (μ : T →ₗ[ℝ] ℝ) :=
  ∀ α ∈ nodes (fullGroup H.horizontal) Y,
    ∀ v ∈ hSpace T μ, ∀ w ∈ hSpace T (μ - α), e.ad (i v) (i w) = 0

def Cubic (H : Stratified e D i c) (Y : T) (μ : T →ₗ[ℝ] ℝ) :=
  ∀ α ∈ nodes (fullGroup H.horizontal) Y,
    ∀ v ∈ hSpace T μ, ∀ w ∈ hSpace T (μ - α), e.ad (i v) (e.ad (i v) (i w)) = 0

def Full (_H : Stratified e D i c) :=
  ∀ τ : Forms.Form V 2, ∃ l : Dual ℝ L, ∀ v w, l (e.ad (i v) (i w)) = τ ![v,w]

def SimpleFixed (H : Stratified e D i c) (Y : T) (B : Chain L 2) :=
  ∀ α ∈ nodes (fullGroup H.horizontal) Y, ∀ X ∈ rootSpace (fullGroup H.horizontal) T α,
    pushChain (extend H (NormedSpace.exp X)) 2 B = B

universe w

structure Descent (H : Stratified e D i c) (Y : T) (μ : T →ₗ[ℝ] ℝ) : Prop where
  quadratic : Quadratic H Y μ →
    ∀ {W : Type w} [LieRing W] [LieAlgebra ℝ W] [FiniteDimensional ℝ W] {f : V →ₗ[ℝ] W},
      Target H f →
      (∀ α ∈ nodes (fullGroup H.horizontal) Y,
        ∀ v ∈ hSpace T μ, ∀ w ∈ hSpace T (μ - α), ⁅f v,f w⁆ = 0) → Extends H f
  cubic : Full H → Cubic H Y μ →
    ∀ {W : Type w} [LieRing W] [LieAlgebra ℝ W] [FiniteDimensional ℝ W] {f : V →ₗ[ℝ] W},
      Target H f →
      (∀ α ∈ nodes (fullGroup H.horizontal) Y,
        ∀ v ∈ hSpace T μ, ∀ w ∈ hSpace T (μ - α), ⁅f v,⁅f v,f w⁆⁆ = 0) → Extends H f
  highest : Quadratic H Y μ → ∀ {δ} {B : Chain L 2},
    Pure H μ 2 δ B → Cycle e B → SimpleFixed H Y B → B ≠ 0 →
    (∃ Z : T, Z.val ∈ derived (alg (fullGroup H.horizontal)) ∧ 0 < 2 * μ Z - δ Z) →
    δ ∈ nodes (fullGroup H.horizontal) Y

end SymbolLoss

end QINilpotent.PaperII
