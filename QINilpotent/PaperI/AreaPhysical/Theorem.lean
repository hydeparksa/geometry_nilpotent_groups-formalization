module

public import QINilpotent.PaperI.AreaPhysical.Affine

/-! Paper I §4, the area estimate at exponent one. The second row can vary from letter to letter. -/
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

structure AreaEstimate (e : ExpChart G L) (d : ExpChart A M) (J : Subgroup A) (N : Submodule ℝ M)
    (Y : ι → M) (a : ι → ℝ) (ν : Measure G) [IsHaarMeasure ν] (σ : DyadicLaw G)
    (P : Spatial T) (hs : T.Strong) (hπ : Continuous π) (f : A → Hilbert μ) : Prop where
  regular : ∀ n, Regular (normalised σ 1 (f ∘ π) n)
  maximal : MaximalBoxes ν (normalised σ 1 (f ∘ π))
  high : High (e := e) (Square μ) (ν.map e.exp.symm)
    (atHeight 1 (paired ν (sample σ (f ∘ π)) (sample_cont σ (regular_base (regular 0)).continuous)))
  product : ∀ {x : Hilbert μ}, ∀ hx : PolyMoments μ x, High (e := e) (Square μ) (ν.map e.exp.symm)
    (withShifts ν σ (pullSpatial P π) (pullStrong hs hπ)
      (normalised σ 1 (f ∘ π)) regular (fun _ => x) (fun _ => hx.all))
  doubled : ∀ j, a j = 2 → ∀ {g β}, ∀ k : PhysicalRow d T J N g β, ∀ hY : Y j ∈ N,
    Tested (e := e) (Square μ) (ν.map e.exp.symm) 1
      (withShifts ν σ (pullSpatial P π) (pullStrong hs hπ)
        (sample σ (f ∘ π)) ((regular_base (regular 0)).sample σ)
        (fun _ => β (Y j)) (fun _ => (k.moments _ hY).all))

include C mJ h H l phys inside weights in
theorem PhysicalRow.area : AreaEstimate e d J N Y a ν σ P hs hπ f := by
  have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  have : SecondCountableTopology G := e.exp.symm.secondCountableTopology
  have := haar_log e δ ν H.smooth
  have := haar_right e δ ν H.smooth
  have := haar_inv e δ ν H.smooth
  obtain ⟨D,r,t⟩ := l.shrinks H v
  obtain ⟨B,hB⟩ := h.affine C mJ P hs H v l hπ phys ν inside weights
  refine ⟨hB.approximation.regular,hB.maximal,?_,?_,?_⟩
  · rw [← normalised_pair σ 1 (h.cont hπ (Powers.hom_in H v phys mJ inside))]
    exact hB.high
  · intro x hx
    exact hB.product_fixed H v _ (pullSpatial P π) t hx
  intro j hj g β k hY
  have hd : Y j ∈ derived d N := by
    rcases weights j with hj' | ⟨_,h'⟩
    · linarith
    exact h'
  have I : Letter e σ (pull T π) (i (v j)) 2 :=
    hj ▸ l.letter (pullStrong hs hπ) (pullSpatial P π) j
  obtain ⟨p,q,hq⟩ := h.window C mJ P hs hd
  obtain ⟨p',q',hq'⟩ := k.window C mJ P hs hd
  exact I.doubled t (stratifiedLaw H) hB.approximation.regular hB.maximal
    (h.along (Powers.hom_in H v phys mJ inside) hY (phys j))
    ((return_window_iff (phys j)).mpr hq) ((return_window_iff (phys j)).mpr hq')

end QINilpotent.PaperI.Areas
