module

public import QINilpotent.PaperII.Pfaffian.Riesz

/-! A closed form of positive weight which is fixed by lowerings and the normalised chamber group detects a highest class. -/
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

namespace Data
variable (d : Data (fullGroup H.horizontal) Y α U)
    (h : Summit (fullGroup H.horizontal) Y μ x)

include h in
theorem form_test {C : Chain L (n+1)} (f : Form L (n+1)) (p : Forms.Closed e f)
    (even : Even j) (w : C ∈ grade e D j (n+1)) (z : Cycle e C) (a : C f ≠ 0)
    (pos : 0 < t)
    (v : ∀ B, pushChain (axis H α) (n+1) B f = Real.exp t * B f)
    (k : ∀ X, Based (fullGroup H.horizontal) Y μ α X → ∀ B, pushChain (extend H X) (n+1) B f = B f)
    (l : ∀ u s B, pushChain (extend H (flow (d.lower u) s)) (n+1) B f = B f) :
    positiveTest H (fullGroup H.horizontal) := by
  obtain ⟨W,ng,ip,fd,σ,q,word⟩ := words_exist e i c
  obtain ⟨b⟩ := bridge d.polar word n j
  obtain ⟨y,m,r⟩ := b.represents f p (C := C) ⟨z,graded_iff.mp w⟩ a
  apply d.peak_test (tested d.polar word n j) (ν := label μ α j t) (z := y)
  · refine ⟨m,?_,?_,?_⟩
    · have eq := d.class_weight (j := j) (n := n) (k := 0) (t := t) (z := y)
        h.toGenerated word
      rw [zero_smul,add_zero,Nat.cast_zero,mul_zero,add_zero] at eq
      apply eq.mpr
      have g := b.dual_action f r d.axis_mem (r := Real.exp t) (fun u => v _)
      rwa [adj_flow,d.torus.sym (coroot α).property] at g
    · intro X u
      have g := adj_Mstar u
      have b₀ (s) : pushChain (extend H (X†)) (n+1) (b.repr s) f = 1 * b.repr s f := by
        rw [one_mul]
        rcases d.normalise h g with c|c
        · exact k _ c _
        rw [← d.even_action (graded_iff.mpr (b.cycle s).2) g even]
        exact k _ c _
      have u₀ := b.dual_action f r (d.chamber g).full b₀
      rwa [ContinuousLinearMap.adjoint_adjoint,one_smul] at u₀
    intro u
    rw [d.R_apply]
    apply Detection.kills_of_constant
    intro s
    have e := b.dual_action f r (d.closed.line (d.member u).1 s)
      (r := 1) (fun y => by rw [one_mul]; exact l u s _)
    rwa [adj_flow,one_smul] at e
  have g := d.label_value μ j 0 t
  rw [zero_smul,add_zero,Nat.cast_zero,mul_zero,add_zero] at g
  rwa [g]

end Data

end QINilpotent.PaperII.RankOne
