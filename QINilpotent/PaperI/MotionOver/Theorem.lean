module

public import QINilpotent.PaperI.MotionOver.Layers

/-! Two-length transport in the entire second layer of any attained ideal. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω L : Type u} {G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)}
variable [IsTopologicalGroup H] {m : ℕ} (D : CentralFiltration d m)
variable [IsProbabilityMeasure μ]
variable [IsTopologicalGroup G] [FiniteDimensional ℝ L] {c : ℕ} (C : CentralFiltration e c)
namespace Cocycle
variable {F : Cocycle μ G d}
variable {U W : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    [AddCommGroup W] [Module ℝ W]
    (h : F.Marked e S θ) (mom : ∀ a, PolyMoments μ (rep (θ a)))

include h mom C

theorem Marked.le_transport :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (T : Piece (second I) (third I) W)
      (hn : Attains I θ), TwoLengths (Scaling.residual S θ V C (h.firstMap D C I hn)) (beta V T) := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  let _ : LieModule.IsNilpotent M M := nilpotence D
  intro _ _ I V T hn
  let b := h.firstMap D C I hn
  obtain ⟨P,hP⟩ := h.cuts C
  have mc := h.mc D C
  obtain ⟨R⟩ := Mark.transport C D h.stationary I V mc hn
  have hi := (concentrated_iff D I).mpr hn
  have inner : ∀ g ∈ b.D C, mean μ (θ (e.exp.symm g)) ∈ I.toSubmodule :=
    fun g hg => (b.mem_D C g).mp hg
  have mark : ∀ ⦃g⦄, g ∈ b.D C → ∀ ⦃k⦄, k ∈ b.D C →
      V.p (mean μ (θ (e.exp.symm (g*k)))) =
        V.p (mean μ (θ (e.exp.symm g))) + V.p (mean μ (θ (e.exp.symm k))) :=
    fun _ hg _ hk => b.mul V C hg hk
  apply twoLengths_of_rows
  intro l A A' le kill
  have Q := layer_pair D I V T l
  let m := h.innerMotion D Q hi inner mark
  exact pair_kill h.stationary C.smooth mc hn V hP R h.strong C b h.acts.spatial
    (eta_moments D mom V.p) m
    (fun X hx => h.motionAlong D mom Q hi inner mark X fun t =>
      (b.exp_mem C _).mpr ((FirstMap.inner (avg θ) I).smul_mem t hx))
    (fun g hg f => h.motion_row D Q hi inner mark f g hg) le kill

end Cocycle

end QINilpotent.PaperI.Scaling
