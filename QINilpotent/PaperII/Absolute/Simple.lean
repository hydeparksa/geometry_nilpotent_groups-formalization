module

public import QINilpotent.PaperII.Absolute.Height

/-! A unique highest line gives simplicity and cyclic generation by the lowerings. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne LastLowering
open scoped Submodule

variable {W ι : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {P Q : Submodule ℝ W} {X : ι → W →L[ℝ] W} {x y z w : W}

structure SimpleTop (X : ι → W →L[ℝ] W) (P : Submodule ℝ W) (x : W) : Prop where
  mem : x ∈ P
  ne : x ≠ 0
  highest : ∀ i, ((X i)†) x = 0
  stable : ∀ i, X i ∈ preserving P
  adj : ∀ i, (X i)† ∈ preserving P
  finite : ∀ z ∈ P, FiniteHeight (fun i => (X i)†) z
  unique : ∀ z ∈ P, (∀ i, ((X i)†) z = 0) → ∃ t : ℝ, z = t • x

namespace SimpleTop
variable (h : SimpleTop X P x)
include h

theorem hit (k : Q ≤ P) (t : ∀ i, (X i)† ∈ preserving Q) (n : Q ≠ ⊥) : x ∈ Q := by
  by_contra v
  obtain ⟨z,u,p⟩ := (Submodule.ne_bot_iff _).mp n
  apply p
  apply (h.finite z (k u)).detects u t
  intro y m b
  obtain ⟨r,rfl⟩ := h.unique y (k m) b
  by_cases a : r = 0
  · rw [a,zero_smul]
  exact (v ((Q.smul_mem_iff a).mp m)).elim

theorem generate (k : Q ≤ P) (t : ∀ i, X i ∈ preserving Q) (m : x ∈ Q) : P = Q := by
  refine Spectrum.span_criterion k ?_
  intro z p q
  by_contra n
  have v : ∀ i, (X i)† ∈ preserving (P ⊓ Qᗮ : Submodule ℝ W) := by
    intro i y l
    refine ⟨h.adj i _ l.1,?_⟩
    apply (Submodule.mem_orthogonal Q _).mpr
    intro a b
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact (Submodule.mem_orthogonal _ _).mp l.2 _ (t i _ b)
  have w := h.hit inf_le_left v ((Submodule.ne_bot_iff _).mpr ⟨z,⟨p,q⟩,n⟩)
  exact h.ne (inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp w.2 _ m))

theorem simple (k : Q ≤ P) (s : ∀ i, X i ∈ preserving Q) (t : ∀ i, (X i)† ∈ preserving Q)
    (n : Q ≠ ⊥) : P = Q := h.generate k s (h.hit k t n)

end SimpleTop

end QINilpotent.PaperII.Higher
