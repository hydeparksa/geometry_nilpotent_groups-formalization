module

public import QINilpotent.PaperII.Homology.Invariant

/-! Realise each homogeneous homology group in one orthogonal
quotient of exterior powers. The discarded space also contains all
relations between the bracket words. -/
@[expose] public section
namespace QINilpotent.PaperII.Homology
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Representation Forms Cartan
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {n j : ℕ}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L}

noncomputable def lifted (q : W →ₗ[ℝ] L) (S : Submodule ℝ (Chain L (n+1))) :=
  S.comap (chain q (n+1))

noncomputable def classes (H : Stratified e D i c) (q : W →ₗ[ℝ] L) (n j : ℕ) :=
  lifted q (cycles e D n j) ⊓ (lifted q (boundaries H n j))ᗮ

theorem words_natural (h : Words e i c σ q) (m : Realises H a A) (w : W) :
    A (q w) = q (σ.act (operator a) w) := by
  have f (v) : A (i v) = i (operator a v) := by
    obtain ⟨U,hu,k⟩ := m
    exact e.exp.injective ((k _).trans (hu.2 v))
  exact h.maps (operator a) A.toLinearMap f (fun v y =>
    (bracket m (i v) y).trans (by rw [f]; rfl)) w

theorem equivariant (h : Words e i c σ q) (m : Realises H a A) (x : ⋀[ℝ]^n W) :
    chain q n ((σ.exterior n).act (operator a) x) = pushChain A n (chain q n x) :=
  ContinuousLinearMap.ext (chain_natural (words_natural h m) x)

theorem lifted_invariant (H : Stratified e D i c) (h : Words e i c σ q)
    (S : Submodule ℝ (Chain L (n+1)))
    (s : ∀ ⦃a A⦄, Realises H a A → ∀ ⦃C⦄, C ∈ S → pushChain A (n+1) C ∈ S) :
    Invariant (ofAction (fullGroup H.horizontal) (σ.exterior (n+1))) (lifted q S) := by
  rintro _ ⟨a,ma,rfl⟩ x hx
  obtain ⟨A,m⟩ := realisation ma
  change chain q (n+1) ((σ.exterior (n+1)).act (operator a) x) ∈ S
  rw [equivariant h m]
  exact s m hx

theorem invariant (p : PolarGroup (fullGroup H.horizontal)) (h : Words e i c σ q)
    (n j : ℕ) :
    Invariant (ofAction (fullGroup H.horizontal) (σ.exterior (n+1))) (classes H q n j) :=
  (lifted_invariant H h _ (fun _ _ m _ b => push_cycle m b)).inf
    ((lifted_invariant H h _ (fun _ _ m _ b => push_boundary m b)).orthogonal p)

noncomputable def representation (p : PolarGroup (fullGroup H.horizontal)) (h : Words e i c σ q)
    (n j : ℕ) : Rep (fullGroup H.horizontal) (classes H q n j) :=
  (invariant p h n j).rep

theorem class_action (p : PolarGroup (fullGroup H.horizontal)) (h : Words e i c σ q)
    (m : Realises H a A) (v : classes H q n j) :
    chain q (n+1) ((representation p h n j).act (operator a) v).val =
      pushChain A (n+1) (chain q (n+1) v.val) := by
  rw [representation,Invariant.act _ (mem_operators.mpr (m.mem H))]
  exact equivariant h m _

end QINilpotent.PaperII.Homology
