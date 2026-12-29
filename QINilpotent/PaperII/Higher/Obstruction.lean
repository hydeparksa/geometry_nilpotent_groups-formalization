module

public import QINilpotent.PaperII.Higher.Raise

/-! An internal highest class of even degree and even loss is trivial on the derived Cartan under failure of the positive test. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne
open scoped Submodule

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {a : V ≃ₗ[ℝ] V} {A : V →L[ℝ] V} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {J I : Set (T →ₗ[ℝ] ℝ)}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L} {b : ℕ} {C : Chain L n} {N : Submodule ℝ L}

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ L] in
theorem EvenLoss.inside (a : EvenLoss J ξ) : ξ ∈ AddSubmonoid.closure J := by
  obtain ⟨_,m,rfl⟩ := a
  exact add_mem m m

theorem positive_degree (h : Words e i c σ q) {z : classes H q n j}
    (nz : z ≠ 0) : 0 < j := by
  obtain ⟨v,rfl⟩ := class_surjective H (h.surjective H) n j z
  have t : v.val ≠ 0 := by
    intro w
    exact nz ((class_zero H (h.surjective H) v).mpr (by rw [w]; exact Submodule.zero_mem _))
  exact lt_of_lt_of_le (Nat.succ_pos _) (Euler.weight_lower H v.property.2 t)

namespace Frame
variable (f : Frame (fullGroup H.horizontal) Y μ x)
include f

theorem annihilates (a : J ⊆ nodes (fullGroup H.horizontal) Y)
    (l : EvenLoss J ξ) (p : Even j) (t : SeparatesNodes (fullGroup H.horizontal) Y J ξ)
    (h : Words e i c σ q) {z : classes H q n j} (nz : z ≠ 0)
    (m : z ∈ weight ((representation f.polar h n j).axis T) ((j:ℝ) • μ - ξ))
    (g : InternalHighest (representation f.polar h n j) Y J z)
    (bad : ¬ positiveTest H (fullGroup H.horizontal))
    (Z : T) (d : Z.val ∈ derived (alg (fullGroup H.horizontal))) :
    ((j:ℝ) • μ - ξ) Z = 0 := by
  by_contra v
  apply bad
  refine ray_test f.polar (.self _) (tested f.polar h n j) f.torus f.regular
    (f.ray a l.inside h nz m g) (f.nonnegative a l p t h m) ?_
  rcases lt_or_gt_of_ne v with w|w
  · exact ⟨-Z,Submodule.neg_mem _ d,by rw [map_neg]; exact neg_pos.mpr w⟩
  exact ⟨Z,d,w⟩

theorem whole_of_zero (a : J ⊆ nodes (fullGroup H.horizontal) Y)
    (l : ξ ∈ AddSubmonoid.closure J) (p : 0 < j)
    (v : ∀ Z : T, Z.val ∈ derived (alg (fullGroup H.horizontal)) → ((j:ℝ) • μ - ξ) Z = 0) :
    piece μ J = ⊤ ∧ ∀ α ∈ J, (j:ℝ) * μ (coroot α) - ξ (coroot α) = 0 := by
  refine ⟨?_,fun α b => v _ (f.coroot_derived (a b))⟩
  by_contra n
  obtain ⟨Z,d,r,u⟩ := f.proper_positive a n
  have t := v Z r
  rw [LinearMap.sub_apply,LinearMap.smul_apply,loss_vanish d.vanish l,
    sub_zero,smul_eq_mul] at t
  exact (mul_pos (by positivity : 0 < (j:ℝ)) u).ne' t

end Frame

end QINilpotent.PaperII.Higher
