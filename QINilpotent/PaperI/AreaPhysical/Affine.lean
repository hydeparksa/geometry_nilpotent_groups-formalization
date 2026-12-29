module

public import QINilpotent.PaperI.AreaPhysical.One

/-! On the original list, ordinary letters give fixed fields and doubled letters use their physical windows. -/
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
variable [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [IsHaarMeasure ν]
    [MeasurableSpace L] [BorelSpace L]
variable (inside : ∀ j, Y j ∈ N) (weights : ∀ j, a j = 1 ∨ (a j = 2 ∧ Y j ∈ derived d N))

namespace PhysicalRow
include C mJ P hs h H l hπ phys inside weights

theorem affine :
    ∃ B : ι → ℕ → Hilbert μ,
      AffineEstimate H v ν σ (pullStrong hs hπ) (normalised σ 1 (f ∘ π))
        (normalised_cont σ 1 (h.cont hπ (Powers.hom_in H v phys mJ inside))) B := by
  have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  have : SecondCountableTopology G := e.exp.symm.secondCountableTopology
  have := haar_log e δ ν H.smooth
  have := haar_right e δ ν H.smooth
  have := haar_inv e δ ν H.smooth
  obtain ⟨D,r,t⟩ := l.shrinks H v
  have into := Powers.hom_in H v phys mJ inside
  have hc := h.cont hπ into
  have vel := fun j => h.along into (inside j) (phys j)
  have old := initial_cost H v l (pullSpatial P π) (pullStrong hs hπ) (h.additive into) vel
    (fun j => h.moments _ (inside j)) (u := 2) (fun j => by
      rcases weights j with hj | ⟨hj,_⟩ <;> linarith)
  refine Areas.affine H v (pullStrong hs hπ) (pullSpatial P π) t zero_lt_one hc
    (h.additive into) old ?_
  intro j
  let I := l.letter (pullStrong hs hπ) (pullSpatial P π) j
  rcases weights j with hj | ⟨hj,hY⟩
  · have K : Letter e σ (pull T π) (i (v j)) 1 := hj ▸ I
    exact Or.inl (K.fixed _ hc (vel j) (h.moments _ (inside j)))
  have K : Letter e σ (pull T π) (i (v j)) 2 := hj ▸ I
  obtain ⟨p,q,hq⟩ := h.window C mJ P hs hY
  exact Or.inr (K.split _ hc (vel j) ((return_window_iff (phys j)).mpr hq))

end PhysicalRow

end QINilpotent.PaperI.Areas
