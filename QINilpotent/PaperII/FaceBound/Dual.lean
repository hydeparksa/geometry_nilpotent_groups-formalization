module

public import QINilpotent.PaperII.FaceImage.Compare

/-! Read the coefficient of one simple root in a loss by evaluating a torus element. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne LastLowering
open scoped Submodule
open Serre.Symmetriser

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Y Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {S J I : Set (T →ₗ[ℝ] ℝ)}
    {E F : Submodule ℝ V} {H : T} {r : ℝ}
    {b : ℕ}
    {ι κ : Type*} {j l k₀ : ι}
namespace Listing
variable (d : Listing M D μ ι)
variable [DecidableEq ι] [Fintype ι]

omit [DecidableEq ι] [Fintype ι] in
noncomputable def dual (j : ι) : T := Classical.choose (outside d.toChamber
  (show nodes M D \ {d.root j} ⊆ nodes M D from sdiff_subset))

omit [DecidableEq ι] [Fintype ι] in
theorem dual_outside (j : ι) : Outside M D (nodes M D \ {d.root j}) (d.dual j) :=
  Classical.choose_spec (outside d.toChamber sdiff_subset)

omit [Fintype ι] in
theorem dual_value (j l : ι) : d.root l (d.dual j) = if l = j then 1 else 0 := by
  by_cases n : l = j
  · subst l
    exact ((d.dual_outside j).unit _ (d.node j) (fun u => u.2 rfl)).trans (ite_eq_left rfl).symm
  exact ((d.dual_outside j).vanish _ ⟨d.node l,d.inj.ne n⟩).trans (ite_eq_right n).symm

omit [DecidableEq ι] [Fintype ι] in
theorem dual_pos (u : Wall.Full (Set.range d.root) ξ) (j : ι) : 0 < ξ (d.dual j) := by
  obtain ⟨v,k,rfl⟩ := u.contains (d.root j) ⟨j,rfl⟩
  have t := d.dual_outside j
  rw [LinearMap.add_apply,t.unit _ (d.node j) (fun w => w.2 rfl)]
  exact add_pos_of_pos_of_nonneg one_pos (t.exact (AddSubmonoid.closure_mono d.subset k)).1

omit [DecidableEq ι] in
theorem combination_dual (v : Option ι → ℝ) (j : ι) :
    d.combination v (d.dual j) = v (some j) := by
  classical
  simp [d.combination_apply,d.dual_value]

omit [DecidableEq ι] in
theorem loss_dual (a : Option ι → ℤ) (j : ι) : d.loss a (d.dual j) = (a (some j) : ℝ) :=
  d.combination_dual _ _

omit [DecidableEq ι] in
theorem expand (h : ξ ∈ AddSubmonoid.closure (Set.range d.root)) :
    ∑ j, ξ (d.dual j) • d.root j = ξ := by
  classical
  induction h using AddSubmonoid.closure_induction with
  | mem β k =>
    obtain ⟨l,rfl⟩ := k
    simp [d.dual_value]
  | zero => simp
  | add α β _ _ a b => simp only [LinearMap.add_apply,add_smul,Finset.sum_add_distrib,a,b]

end Listing

end QINilpotent.PaperII.Higher
