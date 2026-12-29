module

public import QINilpotent.PaperI.AreaAffine.Remainder
public import QINilpotent.PaperI.ListInside.All

/-! Fixed stationary fields and square families give distinct alternatives for a first derivative. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

open Estimates Transfer PaperII.Weak Measure
open PaperII
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ}
    {ι : Type*} [Fintype ι] (H : Stratified e δ i c) (v : Basis ι ℝ V)
    {w : Family e μ} {φ : Kernel e}
variable {σ : DyadicLaw G} {S : Action G (Hilbert μ)} {f : G → Hilbert μ}
    {s u : ℝ} {a b : ℕ → Hilbert μ} {B : Set G}


variable [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [IsHaarMeasure ν]
    {X : L} {law : smoothLaw e}

noncomputable def stationary (ν : Measure G) [IsFiniteMeasureOnCompacts ν]
    (σ : DyadicLaw G) (hs : S.Strong) (a : ℕ → Hilbert μ) : Family e μ :=
  paired ν (fun n => shifted σ S (a n) n) (fun n => shifted_cont σ hs (a n) n)

def FixedDerivative (σ : DyadicLaw G) (hs : S.Strong) (law : smoothLaw e)
    (X : L) (w : Family e μ) : Prop :=
  ∃ x : Hilbert μ, PolyMoments μ x ∧ D law X w = stationary ν σ hs (fun _ => x)

def SplitDerivative (σ : DyadicLaw G) (hs : S.Strong) (law : smoothLaw e)
    (X : L) (w : Family e μ) : Prop :=
  ∃ a b : ℕ → Hilbert μ, Squares a ∧ Squares b ∧
    D law X w = D law X (stationary ν σ hs a) + stationary ν σ hs b

def Alternative (σ : DyadicLaw G) (hs : S.Strong) (law : smoothLaw e)
    (X : L) (w : Family e μ) : Prop :=
  FixedDerivative ν σ hs law X w ∨ SplitDerivative ν σ hs law X w

variable {ν} [IsInvInvariant ν] [IsProbabilityMeasure μ]
    [MeasurableSpace L] [BorelSpace L] [IsAddHaarMeasure (ν.map e.exp.symm)]
    {hs : S.Strong} {C q : ℝ} (P : Spatial S) (h : Shrinks σ e C q)

include P h

theorem fixed_maximal (law : smoothLaw e) (hs : S.Strong) {x : Hilbert μ}
    (hx : PolyMoments μ x) (φ : Kernel e) :
    Maximal (fun n => stationary ν σ hs (fun _ => x) n φ) := by
  obtain ⟨R,N,hf⟩ := weight_regular φ
  obtain ⟨_,_,r,w,⟨A⟩⟩ := h.control law (ν := ν) inferInstance R N
  obtain ⟨U,hU,b⟩ := A.majorant hs P hx
  exact ⟨_,hU,fun n => b (hf.mono r w) n⟩

theorem SplitDerivative.tested (k : SplitDerivative ν σ hs law X w) :
    Tested (Square μ) (ν.map e.exp.symm) 0 (D law X w) := by
  obtain ⟨a,b,ha,hb,eq⟩ := k
  rw [eq]
  exact ((h.tested_all hs P law (ν := ν) inferInstance ha.raw).derivative law (squareCosts μ) X).add
    (squareCosts μ) (h.tested_all hs P law (ν := ν) inferInstance hb.raw)

theorem Alternative.tested (k : Alternative ν σ hs law X w) :
    Tested (Square μ) (ν.map e.exp.symm) 1 (D law X w) := by
  rcases k with ⟨x,hx,eq⟩ | b
  · rw [eq]
    exact h.tested_single hs P law inferInstance hx
  · exact (b.tested P h).mono zero_le_one

theorem Alternative.maximal (k : Alternative ν σ hs law X w) (φ : Kernel e) :
    Maximal (fun n => D law X w n φ) := by
  rcases k with ⟨x,hx,eq⟩ | b
  · rw [eq]
    exact fixed_maximal P h law hs hx φ
  · exact (tested_at (b.tested P h) (.trivial _ φ)).maximal

end QINilpotent.PaperI.Areas
