module

public import QINilpotent.PaperI.AuditChoiceGauge.Ambiguity

/-! Paper I, intro:choices. The three assertions involving an ideal depend only on the bracket and the real vector space structure. -/
@[expose] public section
namespace QINilpotent.PaperI.Main.TangentChoice
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

open Choices

theorem transport {M : Type*} (P : ∀ [LieRing M] [LieAlgebra ℝ M]
    [FiniteDimensional ℝ M] [LieModule.IsNilpotent M M], Prop)
    (r s : LieRing M) (a : @LieAlgebra ℝ M _ r) (b : @LieAlgebra ℝ M _ s)
    (eq : r = s) (h : a.toModule.toSMul = b.toModule.toSMul) :
    (let _ := r; let _ := a
     ∀ [f : FiniteDimensional ℝ M] [n : LieModule.IsNilpotent M M], @P r a f n) →
    (let _ := s; let _ := b
     ∀ [f : FiniteDimensional ℝ M] [n : LieModule.IsNilpotent M M], @P s b f n) := by
  subst s
  have t : a = b := LieAlgebra.ext (congrArg (@SMul.smul ℝ M) h)
  subst b
  exact id

universe u
variable {Ω L : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {P : ℕ → Hilbert μ →L[ℝ] Hilbert μ}
    [FiniteDimensional ℝ L] (hs : Stationary S) (law : smoothLaw e)
    {M : Type*} (θ : L → Ω → M) (att fix : Set M → Prop)
    (hP : ScalarCuts e S P) (Λ : Dual ℝ (ℕ → ℝ))

def Entries [LieRing M] [LieAlgebra ℝ M] [FiniteDimensional ℝ M] [LieModule.IsNilpotent M M] :=
  ∀ I : LieIdeal ℝ M, fix I → ∃! k, Intrinsic hs law I θ k

def Simultaneous (ok : (L → M) → Prop)
    [LieRing M] [LieAlgebra ℝ M] [FiniteDimensional ℝ M] [LieModule.IsNilpotent M M] :=
  ∀ I : LieIdeal ℝ M, (∀ J : LieIdeal ℝ M, att J → I ≤ J) → fix I →
    ∃ B : L ≃ₗ[ℝ] M, ok B ∧
      ∀ J : LieIdeal ℝ M, att J →
        ∃ k, Intrinsic hs law J θ k ∧
          (third J).mkQ.toLinearMap.comp B.toLinearMap = k.value hP.space Λ

def Difference {W : Type*} (q : M → W) (R : ℕ → Hilbert μ →L[ℝ] Hilbert μ)
    [LieRing M] [LieAlgebra ℝ M] [FiniteDimensional ℝ M] [LieModule.IsNilpotent M M] :=
  ∀ B B' : L ≃ₗ[ℝ] M, (∀ x y, B (e.ad x y) = ⁅B x,B y⁆) →
    (∀ x y, B' (e.ad x y) = ⁅B' x,B' y⁆) →
    ∀ I : LieIdeal ℝ M, (∀ J : LieIdeal ℝ M, att J → I ≤ J) → fix I →
      ∀ k, Intrinsic hs law I θ k →
      k.PartialValue P ((third I).mkQ.toLinearMap.comp B.toLinearMap) →
      k.PartialValue R ((third I).mkQ.toLinearMap.comp B'.toLinearMap) →
      ∃! A : LieDerivation ℝ M M, (∀ y, B' (B.symm y) = y + A y) ∧
        (∀ y, A y ∈ second I) ∧ (∀ y ∈ second I, A y = 0) ∧
        ((∀ x, q (B x) = q (B' x)) → ∀ y, A y ∈ second I ⊓ layer M 2)

end QINilpotent.PaperI.Main.TangentChoice
