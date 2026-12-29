module

public import QINilpotent.PaperI.AreaPhysical.Setting
public import QINilpotent.PaperI.AreaAuxiliary.Returns

/-! Windows constructed on the auxiliary list descend to the original action. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

open Estimates Transfer PaperII.Weak Measure
open PaperII

variable {A M : Type*} [Group A] [TopologicalSpace A]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {d : ExpChart A M} {J : Subgroup A} {N : Submodule ℝ M}
    {T : Action A (Hilbert μ)} {f : A → Hilbert μ} {α : M → Hilbert μ}
variable [IsTopologicalGroup A] [FiniteDimensional ℝ M] [IsProbabilityMeasure μ]
    {m : ℕ} (C : CentralFiltration d m) (mJ : d.matches J N)
    (P : Spatial T) (hs : T.Strong) (h : PhysicalRow d T J N f α)
variable {G L V : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {π : G →* A} {X : L} {Z : M}
variable [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} (H : Stratified e δ i c)
    {ι : Type*} [Fintype ι] (v : Basis ι ℝ V) {a : ι → ℝ} {Y : ι → M}
    {σ : DyadicLaw G} (l : Letters σ e (fun j => i (v j)) a)
    (hπ : Continuous π)
    (phys : ∀ j, ∀ t : ℝ, π (e.exp (t • i (v j))) = d.exp (t • Y j))

include C mJ

theorem derived_le : derived d N ≤ N := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,y,hy,rfl⟩
  rw [← mJ.restrict_ad C.smooth (⟨x,hx⟩ : N) (⟨y,hy⟩ : N)]
  exact Subtype.property _

include P hs h H l hπ phys

theorem PhysicalRow.windows (inside : ∀ j, Y j ∈ N)
    (span : N ≤ Submodule.span ℝ (Y '' {j | a j = 1}))
    (weights : ∀ j, a j = 1 ∨ (a j = 2 ∧ Y j ∈ derived d N)) :
    ∃ p : ℕ → Hilbert μ, ∀ j, a j = 2 → ∃ q : ℕ → Hilbert μ,
      ReturnWindow d T (Y j) 2 1 (α (Y j)) p q := by
  let : MeasurableSpace L := borel L
  let : BorelSpace L := ⟨rfl⟩
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  have : SecondCountableTopology G := e.exp.symm.secondCountableTopology
  let ν : Measure G := haar
  have := haar_log e δ ν H.smooth
  have := haar_right e δ ν H.smooth
  have := haar_inv e δ ν H.smooth
  have into := Powers.hom_in H v phys mJ inside
  have onto := Powers.covers v C phys mJ
    (span.trans (Submodule.span_mono (image_subset_range _ _)))
  obtain ⟨p,hp⟩ := auxiliary_windows H v l phys hπ C.smooth (h.cont hπ into)
    span weights (pullSpatial P π) (pullStrong hs hπ) (h.additive into)
    (fun j => h.along into (inside j) (phys j)) (fun j => h.moments _ (inside j))
    (fun j => h.orthogonal onto (inside j)) ν
  refine ⟨p,fun j hj => ?_⟩
  obtain ⟨q,hq⟩ := hp j hj
  exact ⟨q,(return_window_iff (phys j)).mp hq⟩

end QINilpotent.PaperI.Areas
