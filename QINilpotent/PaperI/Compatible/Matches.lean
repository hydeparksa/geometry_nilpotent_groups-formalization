module

public import QINilpotent.PaperI.Compatible.Primitive

/-! A linear map has the prescribed intrinsic marking exactly when its image modulo the third term is the map of co:second. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

universe u
variable {Ω L : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {H : Type*} [LieRing H] [LieAlgebra ℝ H] [FiniteDimensional ℝ H]
    {ψ : L →ₗ[ℝ] Values H (Hilbert μ)}
variable {U : Type*} [AddCommGroup U] [Module ℝ U] {N : LieIdeal ℝ H}
variable (hS : Stationary S) (law : smoothLaw e) (h : MC e S ψ) (hn : Attains N ψ)
variable [FiniteDimensional ℝ U] {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] (V : Piece N (second N) U) (T : Piece (second N) (third N) W)
variable [LieModule.IsNilpotent H H] [FiniteDimensional ℝ L]
    {P : ℕ → Space S} (hP : Common e P)
variable (F : (ℕ → ℝ) →ₗ[ℝ] ℝ)
    (correct : ∀ t a, Tendsto t atTop (𝓝 a) → F t = a)

namespace MC

def Matches (B : L →ₗ[ℝ] H) : Prop :=
  ∀ a, B a - avg ψ a ∈ second N ∧
    ∀ l : Dual ℝ W, l (T.p (B a - avg ψ a)) =
      F (fun j => l (h.correction hS law hn V T hP j a))

variable {B : L →ₗ[ℝ] H}

theorem matches_iff {k : L →ₗ[ℝ] W}
    (val : ∀ a (l : Dual ℝ W), l (k a) = F (fun j => l (h.correction hS law hn V T hP j a))) :
    h.Matches hS law hn V T hP F B ↔
      ∀ a, (third N).mkQ (B a) = (third N).mkQ (avg ψ a + T.s (k a)) := by
  constructor
  · intro hm a
    have eq : T.p (B a - avg ψ a) = k a :=
      (evalEquiv ℝ W).injective (LinearMap.ext fun l => ((hm a).2 l).trans (val a l).symm)
    rw [← sub_eq_zero,← map_sub,← sub_sub,← eq]
    apply (Submodule.Quotient.mk_eq_zero (third N).toSubmodule).mpr
    simpa only [neg_sub] using! (third N).neg_mem (T.diff _ (hm a).1)
  · intro he a
    have ht := he a
    rw [← sub_eq_zero,← map_sub,← sub_sub] at ht
    have hz := (Submodule.Quotient.mk_eq_zero (third N).toSubmodule).mp ht
    have hm := (second N).add_mem (third_le N hz) (T.mem (k a))
    have eq := T.kill _ hz
    rw [map_sub,T.inv,sub_eq_zero] at eq
    exact ⟨by simpa only [sub_add_cancel] using! hm, fun l => by rw [eq,val]⟩

end MC

end QINilpotent.PaperI.Mark
