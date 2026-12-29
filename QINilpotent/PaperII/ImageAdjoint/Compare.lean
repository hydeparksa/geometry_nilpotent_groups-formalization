module

public import QINilpotent.PaperII.ImageSource.First

/-! The adjoint representation has a positive form with transpose raising operators. A highest root vector gives a comparison map. -/
@[expose] public section
namespace QINilpotent.PaperII.Images
open Module Set
open Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne
open scoped Submodule
open SymbolLoss
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {Y : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {S J I : Set (T →ₗ[ℝ] ℝ)}
    {E F : Submodule ℝ V} {H : T} {r : ℝ}
variable {ι : Type*} {R : Rules ι}

namespace Source
variable (s : Source M Y μ x R)
variable {f : V →ₗ[ℝ] (V →L[ℝ] V)}

structure Model (Z : V →L[ℝ] V) : Prop where
  killed : ∀ i, br ((s.F i)†) Z = 0
  marked : ∀ i j, br (br ((s.F i)†) (s.F j)) Z = R.mark i j • Z

omit [FiniteDimensional ℝ V] in
theorem commute (A B Z : V →L[ℝ] V) :
    br A (br B Z) - br B (br A Z) = br (br A B) Z := by
  rw [br_jacobi,add_sub_cancel_right]

noncomputable def model (m : s.Model Z) : Peak R (V →L[ℝ] V) where
  top := Z
  F i := br (s.F i)
  E i := br ((s.F i)†)
  killed := m.killed
  marked i j := (commute ((s.F i)†) (s.F j) Z).trans (m.marked i j)
  move i j k A := by
    simp only [neutral_apply,commute]
    rw [br_jacobi,s.relation,map_smul br,LinearMap.smul_apply,add_comm]

theorem model_positive (m : s.Model Z) : (s.model m).Positive frob :=
  ⟨fun _ h => frob_zero h,frob_symm,fun i A B => by
    change frob A (br (s.F i) B) = frob (br ((s.F i)†) A) B
    rw [frob_br,ContinuousLinearMap.adjoint_adjoint]⟩

theorem find_model (m : s.Model Z) :
    ∃ f : V →ₗ[ℝ] (V →L[ℝ] V), Intertwines s.peak (s.model m) f :=
  compare s.peak_highest (s.model_positive m) s.peak_spans

end Source

end QINilpotent.PaperII.Images
