module

public import QINilpotent.PaperI.AuditChoiceGauge.Intrinsic

/-! Direction by direction, the weak derivatives, the changed velocity and the entire intrinsic entry depend only on the logarithm modulo null sets. -/
@[expose] public section
namespace QINilpotent.PaperI
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

open Choices Scaling

universe u
variable {Ω L : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {P : ℕ → Hilbert μ →L[ℝ] Hilbert μ}
    [FiniteDimensional ℝ L]
    {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {b b' : Ω → M} {w w' : L → Ω → M}

omit [IsProbabilityMeasure μ] in
theorem Scaling.WeakLog.unique (law : smoothLaw e) (strong : S.Strong)
    (h : WeakLog S e b w) (h' : WeakLog S e b' w') (eq : b =ᵐ[μ] b') (x : L) :
    w x =ᵐ[μ] w' x := by
  obtain ⟨p,hp⟩ := (realise b (fun f => h.poly.all.linear f 2 (by simp))).exists
  obtain ⟨q,hq⟩ := (realise (w x) (fun f => (h.deriv x).all.linear f 2 (by simp))).exists
  obtain ⟨r,hr⟩ := (realise (w' x) (fun f => (h'.deriv x).all.linear f 2 (by simp))).exists
  have he : q = r := LinearMap.ext fun l => HasDerivAt.unique
    ((h.row hp hq l).toStrong strong law) ((h'.row (hp.congr eq) hr l).toStrong strong law)
  subst r
  exact hq.unique hr

theorem Choices.Intrinsic.congr
    {N : Type*} [LieRing N] [LieAlgebra ℝ N] [FiniteDimensional ℝ N] [LieModule.IsNilpotent N N]
    {I : LieIdeal ℝ N} {θ θ' : L → Ω → N}
    {k : Entry e S (L →ₗ[ℝ] N ⧸ third I)} {hs : Stationary S} {law : smoothLaw e}
    (h : Intrinsic hs law I θ k) (eq : ∀ a, θ a =ᵐ[μ] θ' a) : Intrinsic hs law I θ' k := by
  obtain ⟨ψ,hψ,m,n,rfl⟩ := h
  exact ⟨ψ,fun x => (eq x).symm.trans (hψ x),m,n,rfl⟩

end QINilpotent.PaperI
