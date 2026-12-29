module

public import QINilpotent.PaperII.SymbolTestChain.Twist
public import QINilpotent.PaperII.Parabolic.Weights
public import QINilpotent.PaperII.Retract.Splitting
public import QINilpotent.PaperII.Neutral.Basis

/-! Record Carnot degree and loss as two simultaneous weights. Subtracting
μ from each horizontal weight makes insertion of a top letter preserve loss. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolTest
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

noncomputable abbrev cone (H : Stratified e D i c) (Y : T) :=
  AddSubmonoid.closure (nodes (fullGroup H.horizontal) Y)

noncomputable def normal (μ : T →ₗ[ℝ] ℝ) (Z : T) :=
  Real.exp (-μ Z) • flow Z.val 1

noncomputable def toral (H : Stratified e D i c) (μ : T →ₗ[ℝ] ℝ) (Z : T) :=
  extend H (normal μ Z)

/-- Vector of degree j+1 and loss δ. -/
def Letter (H : Stratified e D i c) (μ : T →ₗ[ℝ] ℝ) (j : ℕ) (δ : T →ₗ[ℝ] ℝ) (x : L) :=
  x ∈ stratum e i j ∧ ∀ Z : T, toral H μ Z x = Real.exp (-δ Z) • x

/-- Chain of degree j and loss δ. -/
def Pure (H : Stratified e D i c) (μ : T →ₗ[ℝ] ℝ) (j : ℕ) (δ : T →ₗ[ℝ] ℝ)
    (C : Chain L n) :=
  chainWeight e D j C ∧ ∀ Z : T, pushChain (toral H μ Z) n C = Real.exp (-δ Z) • C

variable (g : Generated (fullGroup H.horizontal) Y μ)
include g

theorem normal_mem (Z : T) : normal μ Z ∈ operators (fullGroup H.horizontal) := by
  rw [normal,← one_mul (flow _ _),← smul_mul_assoc]
  exact operators_mul (scalar_blocks H _ (Real.exp_pos _)) (g.closed.line (g.torus.le Z.property) _)

theorem toral_realises (Z : T) : ∃ a, Realises H a (toral H μ Z) := by
  obtain ⟨a,ma,eq⟩ := normal_mem g Z
  exact ⟨a,by rw [toral,← eq]; exact extend_realises H ma⟩

theorem letter_of_weight (h : u ∈ hSpace T ν) : Letter H μ 0 (μ-ν) (i u) := by
  refine ⟨mem_first_stratum _ _ _,fun Z => ?_⟩
  have p := (extend_lift H (subset_closure (normal_mem g Z))).first u
  change toral H μ Z (i u) = i (normal μ Z u) at p
  rw [p,normal,smul_apply,flow_eigen (mem_hSpace.mp h _),map_smul,map_smul,smul_smul,
    ← Real.exp_add,LinearMap.sub_apply,one_mul,neg_sub,neg_add_eq_sub]

theorem Letter.ad (h : Letter H μ j δ x) (t : Letter H μ k κ y) :
    Letter H μ (j+k+1) (δ+κ) (e.ad x y) := by
  refine ⟨H.ad_mem h.1 t.1,fun Z => ?_⟩
  obtain ⟨_,m⟩ := toral_realises g Z
  rw [Homology.bracket m,h.2,t.2,map_smul,map_smul,smul_apply,smul_smul,
    ← Real.exp_add,LinearMap.add_apply]
  congr 2
  ring

theorem Pure.boundary (h : Pure H μ j δ B) :
    Pure H μ j δ (boundaryMap H n B) := by
  refine ⟨boundary_weight H h.1,fun Z => ?_⟩
  obtain ⟨_,m⟩ := toral_realises g Z
  apply ContinuousLinearMap.ext
  intro b
  rw [Homology.push_apply,boundary_apply,ce_pull H (Homology.bracket m)]
  exact DFunLike.congr_fun (h.2 Z) (ce e b)

end SymbolTest

end QINilpotent.PaperII
