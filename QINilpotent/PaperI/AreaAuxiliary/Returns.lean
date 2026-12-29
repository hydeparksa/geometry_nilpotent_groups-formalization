module

public import QINilpotent.PaperI.AreaAuxiliary.Cost
public import QINilpotent.PaperI.ReturnWindow.Fields

/-! The return theorem gives simultaneous windows on all the doubled letters of the auxiliary list. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

open Estimates Transfer PaperII.Weak Measure
open PaperII

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ}
    (H : Stratified e δ i c) {σ : DyadicLaw G} {w : Family e μ}
    {X Y : L} {S : Action G (Hilbert μ)}
variable {A M : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {d : ExpChart A M} {π : G →* A} {N : Submodule ℝ M}
variable {ι : Type*} [Fintype ι] (v : Basis ι ℝ V) {a : ι → ℝ} {Y : ι → M}
    {f : A → Hilbert μ} (l : Letters σ e (fun j => i (v j)) a)
    (phys : ∀ j, ∀ t : ℝ, π (e.exp (t • i (v j))) = d.exp (t • Y j))
variable [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν] [SFinite ν] [IsMulRightInvariant ν]
variable [MeasurableSpace L] [BorelSpace L] [IsAddHaarMeasure (ν.map e.exp.symm)]
    [IsInvInvariant ν] [IsProbabilityMeasure μ]

variable {α : ι → Hilbert μ}

include H l phys

theorem auxiliary_windows (hπ : Continuous π) (hd : smoothLaw d) (hc : Continuous (f ∘ π))
    (span : N ≤ Submodule.span ℝ (Y '' {j | a j = 1}))
    (weights : ∀ j, a j = 1 ∨ (a j = 2 ∧ Y j ∈ derived d N))
    (P : Spatial S) (hs : S.Strong) (add : Scaling.Additive S (f ∘ π))
    (vel : ∀ j, Velocity e S (i (v j)) (f ∘ π) (α j))
    (mom : ∀ j, PolyMoments μ (α j)) (centred : ∀ j, α j ∈ (Space.fixed S ⊤).Wᗮ)
    (ν : Measure G) [IsHaarMeasure ν] [SFinite ν] [IsMulRightInvariant ν]
    [IsAddHaarMeasure (ν.map e.exp.symm)] [IsInvInvariant ν] :
    ∃ p : ℕ → Hilbert μ, ∀ j, a j = 2 → ∃ q : ℕ → Hilbert μ,
      ReturnWindow e S (i (v j)) 2 1 (α j) p q := by
  obtain ⟨C,r,t⟩ := l.shrinks H v
  have good (j : ι) (hj : a j = 1) : High (Square μ) (ν.map e.exp.symm)
      (D (stratifiedLaw H) (i (v j))
        (paired ν (normalised σ 1 (f ∘ π)) (normalised_cont σ 1 hc))) := by
    have I : Letter e σ S (i (v j)) 1 := hj ▸ l.letter hs P j
    have alt : Alternative ν σ hs (stratifiedLaw H) (i (v j))
        (paired ν (normalised σ 1 (f ∘ π)) (normalised_cont σ 1 hc)) :=
      Or.inl (I.fixed _ hc (vel j) (mom j))
    exact (alt.tested P t).high
  have hh := auxiliary_high H v l phys hπ hd hc span weights good
  rw [normalised_pair σ 1 hc] at hh
  have old := initial_cost H v l P hs add vel mom (u := 2) (fun j => by
    rcases weights j with hj | ⟨hj,_⟩ <;> linarith)
  obtain ⟨p,hp⟩ := Returns.windows (ν := ν) inferInstance H v l hc add old vel centred mom
    zero_lt_one hh
  refine ⟨p,fun j hj => ?_⟩
  have he := hp j (by rw [hj]; norm_num)
  rwa [hj] at he

end QINilpotent.PaperI.Areas
