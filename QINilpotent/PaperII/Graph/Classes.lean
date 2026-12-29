module

public import QINilpotent.PaperII.Graph.Simple

/-! For a graph permutation the image of the sum of a
neighbourhood class is the sum indexed by the image neighbourhood. -/
@[expose] public section
namespace QINilpotent.PaperII.Graph
open Module Filter Topology Set Metric MeasureTheory NNReal Weak Forms Assignment QINilpotent.PaperII.Relation Leaf
open MeasureTheory.Measure (IsAddHaarMeasure IsHaarMeasure IsMulRightInvariant)
open scoped ContDiff

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type*} {R : ι → Submodule ℝ V} {adj : ι → ι → Prop}
    {a b d : ι} {σ τ : Equiv.Perm ι} {A : V →ₗ[ℝ] V}

def neighbours (adj : ι → ι → Prop) (a : ι) := {b | adj a b}

noncomputable def classSum (R : ι → Submodule ℝ V) (adj : ι → ι → Prop) (S : Set ι) :=
  ⨆ j ∈ {j | neighbours adj j = S}, R j

theorem member_le (R : ι → Submodule ℝ V) (adj : ι → ι → Prop) (a : ι) :
    R a ≤ classSum R adj (neighbours adj a) :=
  le_iSup₂ (f := fun j (_ : j ∈ {j | neighbours adj j = neighbours adj a}) => R j) a rfl

theorem classes_disjoint (r : iSupIndep R) {S T : Set ι} (n : S ≠ T) :
    Disjoint (classSum R adj S) (classSum R adj T) := by
  apply r.disjoint_biSup_biSup
  exact Set.disjoint_left.mpr fun _ h k => n (Eq.trans (Eq.symm h) k)

structure Acts (R : ι → Submodule ℝ V) (adj : ι → ι → Prop)
    (A : V →ₗ[ℝ] V) (σ : Equiv.Perm ι) : Prop where
  sends : ∀ a, (R a).map A = R (σ a)
  preserves : ∀ a b, adj (σ a) (σ b) ↔ adj a b

theorem Acts.neighbourhood (p : Acts R adj A σ) (a : ι) :
    neighbours adj (σ a) = σ '' neighbours adj a := by
  ext j
  obtain ⟨b,rfl⟩ := σ.surjective j
  rw [σ.injective.mem_set_image]
  exact p.preserves _ _

theorem Acts.class_iff (p : Acts R adj A σ) (a b : ι) :
    neighbours adj (σ a) = neighbours adj (σ b) ↔ neighbours adj a = neighbours adj b := by
  rw [p.neighbourhood,p.neighbourhood,σ.injective.image_injective.eq_iff]

theorem Acts.class_image (p : Acts R adj A σ) (a : ι) :
    (classSum R adj (neighbours adj a)).map A = classSum R adj (neighbours adj (σ a)) := by
  simp only [classSum,Submodule.map_iSup,p.sends,mem_ofPred_eq]
  apply le_antisymm
  · exact iSup₂_le fun j h => le_iSup₂ (f := fun j (_ : neighbours adj j =
      neighbours adj (σ a)) => R j) (σ j) ((p.class_iff j a).mpr h)
  apply iSup₂_le
  intro j hj
  obtain ⟨b,rfl⟩ := σ.surjective j
  exact le_iSup₂ (f := fun j (_ : neighbours adj j = neighbours adj a) => R (σ j))
    b ((p.class_iff b a).mp hj)

theorem Acts.class_eq {B : V →ₗ[ℝ] V} (p : Acts R adj A σ) (q : Acts R adj B τ)
    (r : iSupIndep R) (n : ∀ j, R j ≠ ⊥) (h : ∀ b, adj a b → (R b).map B = (R b).map A) :
    (classSum R adj (neighbours adj a)).map B = (classSum R adj (neighbours adj a)).map A := by
  have eq : Set.EqOn τ σ (neighbours adj a) := fun b hb => r.injective n
    ((q.sends b).symm.trans ((h b hb).trans (p.sends b)))
  rw [p.class_image,q.class_image,p.neighbourhood,q.neighbourhood,eq.image_eq]

theorem class_proper (r : iSupIndep R) (n : ∀ j, R j ≠ ⊥) (h : adj a b) (k : ¬ adj b b) :
    classSum R adj (neighbours adj a) ≠ ⊥ ∧ classSum R adj (neighbours adj a) ≠ ⊤ := by
  have nz (j : ι) : classSum R adj (neighbours adj j) ≠ ⊥ :=
    fun e => n j (bot_unique ((member_le R adj j).trans e.le))
  have ne : neighbours adj a ≠ neighbours adj b := by
    intro e
    exact k (show b ∈ neighbours adj b from e ▸ (show b ∈ neighbours adj a from h))
  refine ⟨nz a,fun t => nz b ?_⟩
  have d := classes_disjoint (adj := adj) r ne
  rwa [t,disjoint_iff,top_inf_eq] at d

end QINilpotent.PaperII.Graph
