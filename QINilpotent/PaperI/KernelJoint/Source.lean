module

public import QINilpotent.PaperI.KernelJoint.Series
public import QINilpotent.PaperI.KernelJoint.Compare
public import QINilpotent.PaperI.KernelList.Inputs
public import QINilpotent.PaperI.AreaPhysical.Windows

/-! The graded comparison on the intrinsic subgroups transfers a vanishing
bracket with the second term to every lift of a passive first marking. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Kernels
open Cuts Mark Detection Scaling Areas Transfer Powers Traces Transport Geometry Ordered Loops
open scoped Classical
universe u
variable {Ω L : Type u} {G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [IsProbabilityMeasure μ]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)}
variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)} {B : Cocycle μ G d}
    {m : ℕ} (D : CentralFiltration d m) {c : ℕ} (C : CentralFiltration e c)
    (h : B.Marked e S θ)
    {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z]


omit [FiniteDimensional ℝ U]
include C h

theorem source_commutes :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (Mark.second I) U) (_hn : Attains I θ)
      (P : Piece (third I) (fourth I) Z), fourth I = ⊥ →
      ∀ X ∈ FirstMap.over (avg θ) V (tensor V P.p).first,
      ∀ Y ∈ derived e (FirstMap.inner (avg θ) I), e.ad X Y = 0 := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  let _ : LieModule.IsNilpotent M M := nilpotence D
  intro _ _ I V hn P flat X hX Y hY
  let b := h.firstMap D C I hn
  let N := FirstMap.inner (avg θ) I
  have hi : d.ideal I.toSubmodule := fun _ _ ht => I.lie_mem ht
  have mK : d.matches (D.subgroup hi.closedUnder) I.toSubmodule := D.exp_mem hi.closedUnder
  have mJ : e.matches (b.D C) N := b.exp_mem C
  obtain ⟨A⟩ := split_exists (restrict C mJ)
  obtain ⟨F⟩ := split_exists (restrict D mK)
  obtain ⟨_,cuts⟩ := h.cuts C
  obtain ⟨_,Φ,w,bij,_⟩ :=
    h.velocity.grinner C D h.acts h.strong h.bounded h.stationary cuts h.dims
      I (h.mc D C) hn b mK A F
  let x : N := ⟨X,hX.1⟩
  let y : N := ⟨Y,Areas.derived_le C mJ hY⟩
  let a : I.toSubmodule := ⟨avg θ X,hX.1⟩
  have fy : y ∈ series (restrict C mJ) 1 := (restrict_second C mJ y).mpr hY
  have first : Φ (A.pr 0 x) = F.pr 0 a := by
    rw [← w.blocks,w.first,Cocycle.narrow_first mK D F x]
    exact Cocycle.innerFirst_surj D mK F a
  have zero : ∀ z ∈ series (restrict D mK) 1, (mK.restrict D.smooth).ad a z = 0 := by
    intro z hz
    have hz' := (restrict_second D mK z).mp hz
    rw [derived_eq D I] at hz'
    apply Subtype.ext
    rw [mK.restrict_ad]
    exact (joint_iff V P flat (show avg θ X ∈ I from hX.1)).mp hX.2 _ hz'
  have eq := compare_bracket A F Φ bij.1 w.blocks w.bracket (series_stop D I mK flat)
    first zero fy
  exact (mJ.restrict_ad C.smooth x y).symm.trans (congrArg Subtype.val eq)

end Kernels

end QINilpotent.PaperI
