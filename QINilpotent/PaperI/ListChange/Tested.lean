module

public import QINilpotent.PaperI.ListChange.Aligned
public import QINilpotent.PaperI.ListInside.All
public import QINilpotent.PaperI.EstimateTests.Square

/-! Paper I, le:listchange. A single random bound for the small tests
is taken before translating the result. The estimate in the large group
comes from the positive diagonal estimate. -/
@[expose] public section
namespace QINilpotent.PaperI.Transfer
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Measure PaperII
open scoped CompactlySupported

open Estimates

variable {G H L M : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [Group H] [MetricSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup M] [NormedSpace ℝ M]
    {e : ExpChart G L} {d : ExpChart H M} {p : H →* G} (hp : Continuous p)
    (law : smoothLaw e) (law' : smoothLaw d)
    {φ : Kernel d} {ψ : Kernel e} {K : Set L} {y : G}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [MeasurableSpace G] [MeasurableSpace H] 
    {ν : Measure G} {η : Measure H} 
    {W : G → Kernel d →ₗ[ℝ] Hilbert μ} {V : Kernel e →ₗ[ℝ] Hilbert μ}
    {σ : DyadicLaw G} {S : Action G (Hilbert μ)}
    {u u' : Family d μ} {v v' : Family e μ}
variable [BorelSpace H] [IsHaarMeasure η] [BorelSpace G] [IsHaarMeasure ν]
    [IsInvInvariant ν] [FiniteDimensional ℝ L] [FiniteDimensional ℝ M]
    [MeasurableSpace L] [BorelSpace L] [MeasurableSpace M] [IsProbabilityMeasure μ]
    {C ρ : ℝ} (hS : S.Strong) (P : Spatial S)
    (hσ : Shrinks σ e C ρ) (hν : IsAddHaarMeasure (ν.map e.exp.symm))

namespace Aligned

variable {hp law}

include hS P hσ hν

omit [IsTopologicalGroup H] in
theorem tested (a : Aligned hp law η ν σ S u v) {ξ : Measure M}
    (h : Tested (Square μ) ξ 0 u) :
    Tested (Square μ) (ν.map e.exp.symm) 0 v := by
  obtain ⟨φ,hφ⟩ := unit_test d η
  obtain ⟨b,B,hB,t⟩ := h.bound (value_compact φ).isCompact
  apply hσ.tested_cover hS P law hν
  intro K hK
  let E := bases p φ (e.exp '' K)
  have hc : IsCompact E := bases_compact hp φ hK
  obtain ⟨A,hA,q⟩ := slice_size hp law φ hc b
  let c := (hB.scale A).abs
  let x := fun n => asVector (c.all n)
  have sq : Square μ (fun n => (x n : Ω → ℝ)) := c.congr fun n => (asVector_ae _).symm
  have pos (n : ℕ) : 0 ≤ x n := asVector_pos _ (fun _ => abs_nonneg _)
  refine ⟨E,b,x,hc,sq,pos,fun ψ hs hj n => ?_⟩
  obtain ⟨i,r⟩ := a n φ ψ
  refine ⟨_,i,fun y hy => ?_,fun y hy => ?_,?_⟩
  · rw [slice_outside hp law hs hy,map_zero]
  · change |S.T (σ.act n y) (u n (slice hp law φ ψ y))| ≤ _
    rw [P.abs]
    apply P.mono
    have e := t _ (slice_supported hp law φ ψ y) (.trivial _ _) A hA (q hj y hy) n
    apply (Lp.coeFn_le _ _).mp
    filter_upwards [e,asVector_ae (c.all n),Lp.coeFn_abs (u n (slice hp law φ ψ y))]
      with ω ho e k
    exact k.le.trans ((ho.trans (le_abs_self _)).trans_eq e.symm)
  rw [r,hφ,one_smul]

variable {V₀ : Type*} [NormedAddCommGroup V₀] [NormedSpace ℝ V₀]
    {i : V₀ →ₗ[ℝ] M} {δ : Dilations H} {c : ℕ}
    [IsMulRightInvariant η] [BorelSpace M]
    (H₀ : Stratified d δ i c) (hη : IsAddHaarMeasure (η.map d.exp.symm))

include hη H₀ in
theorem high (a : Aligned hp law η ν σ S u v)
    (h : High (Square μ) (η.map d.exp.symm) u) :
    ∃ b₀, ∀ b ≥ b₀, ∀ x : M, Tested (Square μ) (ν.map e.exp.symm) 0
      ((D law (d.logHom e p hp x) ^ b) v) := by
  obtain ⟨b₀,q⟩ := h.eventually_power (squareCosts μ) H₀
  exact ⟨b₀,fun b hb x =>
    (a.power (stratifiedLaw H₀) x b).tested hS P hσ hν (q _ hb x)⟩

end Aligned

end QINilpotent.PaperI.Transfer
