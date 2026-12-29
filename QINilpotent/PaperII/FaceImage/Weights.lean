module

public import QINilpotent.PaperII.FaceImage.Placement

/-! The first layer and the weights of the image, with respect to the full torus. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne LastLowering
open scoped Submodule

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Y Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {k n : ℕ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {S J I : Set (T →ₗ[ℝ] ℝ)}
    {E F : Submodule ℝ V} {H : T} {r : ℝ}
    {b : ℕ}
    {ι κ : Type*} {j l k₀ : ι}
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] {i : V →ₗ[ℝ] L}
    {P : ι → V →L[ℝ] V} {R : ι → LieDerivation ℝ L L}
namespace Listing
variable (d : Listing M D μ ι)
variable [DecidableEq ι] (f : Frame M D μ x) (u : ∀ j, UnitLowering M (d.root j) (P j))
    (v : ∀ j, Lifts i (P j) (R j)) (t : Serre.Placement d.matrix (i x) R)
include f u v t

theorem horizontal_image : d.face ≤ (t.image 1).comap i := by
  refine f.minimal_by_lines d.subset t.start ?_
  rintro _ ⟨j,rfl⟩
  refine ⟨_,u j,?_⟩
  intro y m
  change i (P j y) ∈ t.image 1
  rw [← v j y]
  exact t.stable one_pos j m

variable [Fintype ι] {a : Option ι → ℤ} {z : L} {C : LieDerivation ℝ L L}

theorem image_weight (g : LieSubalgebra.lieSpan ℝ L (Set.range i) = ⊤)
    (w : Lifts i H.val C) (k : 0 < a none) (m : z ∈ t.piece a) :
    C z = ((a none : ℝ) * μ H - d.loss a H) • z := by
  let r : Option ι → ℝ := fun j => Option.elim j (μ H) (fun j => -d.root j H)
  have old (j : ι) : ⁅C,R j⁆ = r (some j) • R j := by
    have e := w.lie (v j)
    rw [(u j).1.2 H] at e
    exact e.unique g ((v j).smul _)
  have top : C (i x) = r none • i x := by
    rw [w x,mem_hSpace.mp f.top,map_smul]
    rfl
  have b : Serre.evalLabel r a = (a none : ℝ) * μ H - d.loss a H := by
    rw [Serre.evalLabel,Fintype.sum_option,loss,combination_apply,sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    simp [r]
  obtain ⟨p,h,rfl⟩ := m
  rw [t.project_eigen top old k h,b]

end Listing

end QINilpotent.PaperII.Higher
