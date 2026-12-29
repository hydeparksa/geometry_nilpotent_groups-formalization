module

public import QINilpotent.PaperI.Cones.Input

/-! Paper I §8, le:qual. Applying Input (1) to the quotient of a
leaf requires no strict drop in rank. The invariant displacement
space could still be the entire horizontal space at this stage. -/
@[expose] public section
namespace QINilpotent.PaperI.Cones
open PaperII MeasureTheory Measure NNReal TopologicalSpace Module

universe u v w

variable {G : Type u} {L : Type v} {V : Type w}
    [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c) {E : Submodule ℝ V}
    {B : G ≃ G} {K J : ℝ≥0} {a : V →ₗ[ℝ] V} {o : G}

attribute [local instance] Horizontal.normal_I Horizontal.closed_I homogeneousQuotient
  Submodule.isClosed_of_finiteDimensional isometric_quotient

/-- The quotient of the leaf has zero first kernel. Input (1) applies
even if the original leaf was the whole group. -/
theorem affine_leaf
    (stable : E ≤ H.tensor.comparison (H.tensor.restricted E)) :
    affineLeaf H.horizontal E (H.tensor.restricted E) := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  have : SecondCountableTopology G := e.exp.symm.secondCountableTopology
  let R := H.leaf E
  let N := (leafTensor H.tensor E).common
  have sub : N ≤ R.tensor.common := (H.leaf_common E).le
  have vanish (x y z : E) :
      (R.quotient N).tensor.T (N.mkQ x) (N.mkQ y) (N.mkQ z) = 0 ↔
        H.tensor.T x y z = 0 := by
    rw [R.quotient_tensor,R.common_triple sub,← H.leaf_tensor]
    exact Submodule.coe_eq_zero.symm
  have first : (R.quotient N).tensor.first = ⊥ := by
    apply bot_unique
    intro x hx
    obtain ⟨v,rfl⟩ := N.mkQ_surjective x
    apply (Submodule.Quotient.mk_eq_zero N).mpr
    rw [show N = _ from stable_kernels H.tensor E stable,Triple.mem_first]
    exact fun y z => (vanish v y z).mp ((Triple.mem_first _).mp hx _ _)
  have proj := (R.quotient N).global_iff.mp (affinity (R.quotient N) first)
  refine leaf_of_quotient R.horizontal R.triangular (H.leaf_projection E)
    (H.blocks_on_leaf E ?_) stable (R.quotient_affine N proj)
  intro f k j hf _
  exact R.ae_block haar hf

end QINilpotent.PaperI.Cones
