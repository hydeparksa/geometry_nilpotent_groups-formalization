module

public import QINilpotent.PaperI.AreaBounds.Integral

/-! Restriction of a spatial action to one letter, with its stationary primitive. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

structure Flow (μ : Measure Ω) where
  S : Action (Multiplicative ℝ) (Hilbert μ)
  P : Spatial S
  cont : ∀ x, Continuous (fun t : ℝ => S.T (Multiplicative.ofAdd t) x)

namespace Flow

noncomputable def line {G L : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] (e : ExpChart G L)
    {S : Action G (Hilbert μ)} (P : Spatial S) (hs : S.Strong) (Y : L) : Flow μ :=
  let g : Multiplicative ℝ →* G :=
    { toFun := fun t => e.exp (t.toAdd • Y)
      map_one' := by change e.exp ((0:ℝ) • Y) = 1; rw [zero_smul,e.zero]
      map_mul' := fun t u => e.line Y t.toAdd u.toAdd }
  { S := ⟨S.T.comp g, fun t => S.iso (g t)⟩
    P := ⟨P.shift ∘ g, fun t => P.mp (g t), fun t => P.apply (g t)⟩
    cont := fun x => (hs x).comp (e.exp.continuous.comp (continuous_id.smul continuous_const)) }

variable (U : Flow μ) {K : ℝ≥0∞ → ℝ} {x : Hilbert μ}

noncomputable def T (t : ℝ) := U.S.T (Multiplicative.ofAdd t)

theorem add (s t : ℝ) (x : Hilbert μ) : U.T (s+t) x = U.T s (U.T t x) :=
  U.S.mul (Multiplicative.ofAdd s) (Multiplicative.ofAdd t) _

theorem zero (x : Hilbert μ) : U.T 0 x = x := U.S.one x

theorem continuous (x : Hilbert μ) : Continuous (fun t => U.T t x) := U.cont x

theorem bound (t : ℝ) (h : Bound K x) : Bound K (U.T t x) :=
  ⟨U.P.all _ h.all, fun p hp ht => (U.P.size_eq _ _ p).le.trans (h.le _ hp ht)⟩

noncomputable def primitive (t : ℝ) (x : Hilbert μ) := ∫ s in (0:ℝ)..t, U.T s x

theorem primitive_add (t : ℝ) (x y : Hilbert μ) :
    U.primitive t (x+y) = U.primitive t x + U.primitive t y := by
  simp only [primitive,map_add]
  exact intervalIntegral.integral_add ((U.continuous x).intervalIntegrable _ _)
    ((U.continuous y).intervalIntegrable _ _)

theorem primitive_sub (t : ℝ) (x y : Hilbert μ) :
    U.primitive t (x-y) = U.primitive t x - U.primitive t y := by
  simp only [primitive,map_sub]
  exact intervalIntegral.integral_sub ((U.continuous x).intervalIntegrable _ _)
    ((U.continuous y).intervalIntegrable _ _)

theorem primitive_smul (t c : ℝ) (x : Hilbert μ) :
    U.primitive t (c • x) = c • U.primitive t x := by
  simp only [primitive,map_smul,intervalIntegral.integral_smul]

theorem primitive_bound [IsFiniteMeasure μ] {t : ℝ} (ht : 0 ≤ t) (h : Bound K x) :
    Bound (fun p => t*K p) (U.primitive t x) :=
  Bound.segment ht ((U.continuous x).intervalIntegrable _ _) fun s _ => U.bound s h

end Flow

end QINilpotent.PaperI.Areas
