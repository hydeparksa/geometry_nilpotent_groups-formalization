module

public import QINilpotent.PaperII.SimpleRoots.Reduced

/-! When one simple wall is the whole horizontal space, an exposing torus element excludes every other simple root. -/
@[expose] public section
namespace QINilpotent.PaperII.SimpleRoots
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Propagation FaceOrbit

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}
    {P Q : Submodule ℝ (V →L[ℝ] V)}

theorem unique_node (c : Chamber G D) (a : α ∈ nodes G D)
    (all : piece μ {α} = ⊤) (b : β ∈ nodes G D) : β = α := by
  obtain ⟨H,d⟩ := outside c (singleton_subset_iff.mpr a)
  have f := WallSpectrum.wall_scalar (μ := μ) (d.vanish α (mem_singleton α))
  rw [all] at f
  obtain ⟨X,hX,nX⟩ := mem_adjointWeights.mp b.1.2
  by_contra v
  have t := hX.2 H
  rw [LinearMap.neg_apply,d.unit β b v,neg_one_smul] at t
  apply nX
  apply ContinuousLinearMap.ext
  intro x
  have e : H.val (X x) - X (H.val x) = -X x := DFunLike.congr_fun t x
  rw [f _ trivial,f _ trivial,map_smul,sub_self] at e
  exact neg_eq_zero.mp e.symm

theorem only_positive (c : Chamber G D) (a : α ∈ nodes G D)
    (red : Strings.Reduced G α) (all : piece μ {α} = ⊤) :
    positive G D = {α} := by
  refine le_antisymm ?_ (singleton_subset_iff.mpr a.1)
  intro β b
  apply descent c _ b
  intro δ d ih
  by_cases n : ∀ γ ∈ positive G D, ∀ η ∈ positive G D, γ + η ≠ δ
  · exact unique_node c a all ⟨d,n⟩
  push Not at n
  obtain ⟨γ,h,η,k,rfl⟩ := n
  have u : γ = α := ih _ h (by rw [LinearMap.add_apply]; exact lt_add_of_pos_right _ k.1)
  have v : η = α := ih _ k (by rw [LinearMap.add_apply]; exact lt_add_of_pos_left _ h.1)
  rw [u,v] at d
  exact (red d.2).elim

theorem linked_active (g : Generated G D μ) (b : β ∈ nodes G D) :
    ∃ α ∈ nodes G D, α ∈ active G D μ ∧ Linked G D α β := by
  let I := {α ∈ nodes G D | Linked G D α β}
  have j : I ⊆ nodes G D := fun _ h => h.1
  have l (α) (a : α ∈ I) (γ) (h : γ ∈ nodes G D) (k : γ (sharp T α) < 0) : γ ∈ I :=
    ⟨h,Relation.ReflTransGen.head (show edge G D γ α from ⟨h,a.1,k⟩) a.2⟩
  obtain ⟨α,m,v⟩ := g.component j ⟨β,b,Relation.ReflTransGen.refl⟩ l
  exact ⟨α,m.1,v,m.2⟩

end QINilpotent.PaperII.SimpleRoots
