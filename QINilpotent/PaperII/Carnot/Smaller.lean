module

public import QINilpotent.PaperII.Carnot.CommonIdeal
public import QINilpotent.PaperII.Carnot.Leaf

/-! Paper II §2, red:minimal. The smaller example to which minimality
applies is a quotient of a leaf. It is important to check both the
upper step bound and survival of the third layer. -/
@[expose] public section
namespace QINilpotent.PaperII
open Module NNReal

universe u v w

variable {G : Type u} {L : Type v} {V : Type w} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

def affineProjection {e : ExpChart G L} {D : Dilations G} (P : Horizontal e D V) : Prop :=
  ∀ (f : G ≃ G) (k j : ℝ≥0), LipschitzWith k f → LipschitzWith j f.symm →
    ∃ a : V →ₗ[ℝ] V, ∀ x, P.p (f x) = P.p (f 1) + a (P.p x)

/-- The induction hypothesis uses a fixed upper bound on the step,
and strict descent of the dimension of the horizontal space. -/
def smallerRank (c n : ℕ) : Prop :=
  ∀ {B : Type u} {M : Type v} {W : Type w}
    [Group B] [MetricSpace B] [IsTopologicalGroup B] [IsIsometricSMul B B]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {d : ExpChart B M} {D : Dilations B} {j : W →ₗ[ℝ] M} (K : Stratified d D j c),
    finrank ℝ W < n → K.tensor.first = ⊥ → (∃ x y z, K.tensor.T x y z ≠ 0) →
      affineProjection K.horizontal

namespace Stratified
variable [IsTopologicalGroup G] [FiniteDimensional ℝ V] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c) (E : Submodule ℝ V)

omit [FiniteDimensional ℝ V] in
theorem leaf_common : (leafTensor H.tensor E).common = (H.leaf E).tensor.common := by
  ext a
  rw [Triple.mem_common,Triple.mem_common]
  have eq (b d : E) : (leafTensor H.tensor E).T b d a = 0 ↔
      (H.leaf E).tensor.T b d a = 0 := by
    change H.tensor.T b.val d.val a.val = 0 ↔ _
    rw [← H.leaf_tensor]
    exact Submodule.coe_eq_zero
  simp only [eq]

attribute [local instance] Horizontal.normal_I Horizontal.closed_I homogeneousQuotient
  Submodule.isClosed_of_finiteDimensional isometric_quotient

variable [IsIsometricSMul G G]

theorem quotient_affine (h : affineProjection (H.quotient E).horizontal) :
    quotientAffine H.horizontal E := by
  intro f k j hf hi
  obtain ⟨a,ha⟩ := h f k j hf hi
  have eq : H.horizontal.quotientP E = (H.quotient E).horizontal.p := by
    funext x
    obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective x
    exact (H.quotient_projection E y).symm
  exact ⟨a,by rw [eq]; exact ha⟩

theorem smaller_quotient (lower : smallerRank.{u,v,w} c (finrank ℝ V)) :
    let N := (leafTensor H.tensor E).common
    finrank ℝ (E ⧸ N) < finrank ℝ V →
    (∃ q : Triple (E ⧸ N) L, q.first = ⊥ ∧
      (∀ a b d : E, q.T (N.mkQ a) (N.mkQ b) (N.mkQ d) = H.tensor.T a b d) ∧
      ∃ x y z, q.T x y z ≠ 0) →
    quotientAffine (H.leaf E).horizontal N := by
  intro N rank
  rintro ⟨q,first,eq,x,y,z,ne⟩
  let K := H.leaf E
  let R := (K.quotient N).tensor
  have sub : N ≤ K.tensor.common := (H.leaf_common E).le
  have vanish (a b d : E ⧸ N) : R.T a b d = 0 ↔ q.T a b d = 0 := by
    obtain ⟨a,rfl⟩ := N.mkQ_surjective a
    obtain ⟨b,rfl⟩ := N.mkQ_surjective b
    obtain ⟨d,rfl⟩ := N.mkQ_surjective d
    unfold R
    rw [K.quotient_tensor,K.common_triple sub,eq,← H.leaf_tensor]
    exact (Submodule.coe_eq_zero).symm
  have faithful : R.first = ⊥ := by
    rw [← first]
    ext a
    simp only [Triple.mem_first,vanish]
  apply K.quotient_affine N
  exact lower (K.quotient N) rank faithful ⟨x,y,z,fun hz => ne ((vanish _ _ _).mp hz)⟩

end Stratified
end QINilpotent.PaperII
