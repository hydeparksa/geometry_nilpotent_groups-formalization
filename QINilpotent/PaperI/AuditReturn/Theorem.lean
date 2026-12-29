module

public import QINilpotent.PaperI.AuditReturn.Continuity
public import QINilpotent.PaperI.AuditUniform.Theorem
public import QINilpotent.PaperI.ReturnWindow.Endpoint

/-! Paper I §4, th:return. Only stationary velocities with polynomial moments, centring and the outside high estimate enter the three assertions. The initial cost and continuity on the list are consequences. -/
@[expose] public section
namespace QINilpotent.PaperI.Returns
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

open Scaling Measure Estimates Transfer
open PaperII (Dilations Stratified)
open Areas (Bound BoxCost sample sample_cont paired shifted shifted_cont atHeight atHeight_apply)

variable {G L V ι : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {σ : DyadicLaw G} {w : ι → L} {a : ι → ℝ}
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Action G (Hilbert μ)} {x y : Hilbert μ} {f : G → Hilbert μ}
    {s : ℝ} {α : ι → Hilbert μ}

variable [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν] [FiniteDimensional ℝ L] [IsProbabilityMeasure μ]
    [MeasurableSpace L] [BorelSpace L] (hν : IsAddHaarMeasure (ν.map e.exp.symm))
    [IsInvInvariant ν] [IsMulRightInvariant ν] [Fintype ι]
    (H : Stratified e δ i c) (v : Basis ι ℝ V)
    (l : Letters σ e (fun j => i (v j)) a)
    (hS : S.Strong) (P : Spatial S)
    (add : Scaling.Additive S f)
    (vel : ∀ j, Areas.Velocity e S (i (v j)) f (α j))
    (mom : ∀ j, PolyMoments μ (α j))
    (centred : ∀ j, α j ∈ (Space.fixed S ⊤).Wᗮ)

include H l hS P add vel mom centred hν in
theorem th_return :
    let u := sampled e ν σ f (continuous_increment H v hS add vel)
    let tests := fun (q : Bool) (s : ℝ) => ∃ m, Uniform.Outside μ q (ν.map e.exp.symm) m
      (fun φ n o => atHeight s u n φ o)
    (∀ q s, 0 < s → tests q s → ∀ j, s < a j →
      RayPower e (fun g p => size p (f g)) (i (v j)) (s/a j) ∧
      (l.letter hS P j).flow.Fresh (s/a j) (α j)) ∧
    (∀ s, 0 < s → tests true s →
      ∃ p : ℕ → Hilbert μ, ∀ j, s < a j → ∃ q : ℕ → Hilbert μ,
        Areas.ReturnWindow e S (i (v j)) (a j) s (α j) p q) ∧
    (tests true 0 → ∃ x : Hilbert μ, PolyMoments μ x ∧ ∀ g, f g = S.T g x - x) := by
  intro u tests
  have hf := continuous_increment H v hS add vel
  obtain ⟨k,hk⟩ := (Set.finite_range a).bddAbove
  have old := Areas.initial_cost H v l P hS add vel mom
    (fun j => hk (Set.mem_range_self j))
  have to_high {q s} (h : tests q s) :
      High (Uniform.Class μ q) (ν.map e.exp.symm) (atHeight s u) := by
    let _ := hν
    exact (Uniform.high_iff _).mp h
  refine ⟨fun q s hs ht => ?_,fun s hs ht => ?_,fun ht => ?_⟩
  · have hb : High (BoundedSeq μ) (ν.map e.exp.symm) (atHeight s u) := by
      cases q with
      | false => exact to_high ht
      | true =>
        obtain ⟨m,hm⟩ := to_high ht
        refine ⟨m,fun K hK => ?_⟩
        obtain ⟨b,B,hB,h⟩ := hm K hK
        exact ⟨b,B,Square.bounded hB,h⟩
    exact power hν H v l hf add old vel centred hS P hs hb
  · exact windows hν H v l hf add old vel centred mom hs (to_high ht)
  · have h := to_high ht
    rw [atHeight_zero] at h
    exact primitive hν H v l hf add old vel centred hS P h

end QINilpotent.PaperI.Returns
