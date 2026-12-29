module

public import QINilpotent.PaperI.AreaWindow.Basic

/-! The derivative of the normalised increment and of the stationary primitive on a list. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

open Estimates Transfer PaperII.Weak Measure
open PaperII

variable {G L : Type*} [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {σ : DyadicLaw G} {S : Action G (Hilbert μ)}
    {X : L} {a s : ℝ} {x y z w : Hilbert μ} {f : G → Hilbert μ}
    {p d q b : ℕ → Hilbert μ}

namespace Letter

variable (I : Letter e σ S X a)
include I

theorem normalised_derivative (s : ℝ) (hf : Velocity e S X f x) (n : ℕ) (g : G) :
    HasDerivAt (fun t : ℝ => normalised σ s f n (g * e.exp (t • X)))
      ((2^n:ℝ)^(a-s) • shifted σ S x n g) 0 := by
  rw [Real.rpow_sub (by positivity),div_eq_inv_mul,mul_smul]
  exact (I.derivative hf n g).const_smul (((2^n:ℝ)^s)⁻¹)

theorem shifted_derivative (h : HasLine e S X x y) (n : ℕ) (g : G) :
    HasDerivAt (fun t : ℝ => shifted σ S x n (g * e.exp (t • X)))
      ((2^n:ℝ)^a • shifted σ S y n g) 0 :=
  I.derivative h.velocity n g

theorem window_derivative (k : ReturnWindow e S X a s x p d)
    (hf : Velocity e S X f x) (n : ℕ) (g : G) :
    HasDerivAt (fun t : ℝ => normalised σ s f n (g * e.exp (t • X)) -
      shifted σ S (((2^n:ℝ)^s)⁻¹ • p n) n (g * e.exp (t • X)))
        (shifted σ S ((2^n:ℝ)^(a-s) • (x - d n)) n g) 0 := by
  have hh := (I.normalised_derivative s hf n g).fun_sub
    (I.normalised_derivative s (k.derivative n).velocity n g)
  simp only [normalised,sample,shifted,← smul_sub] at hh
  simp only [normalised,sample,shifted,map_smul,map_sub,← smul_sub]
  exact hh

end Letter

variable [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν] [SFinite ν] [IsMulRightInvariant ν]

theorem paired_derivative {F U : ℕ → G → Hilbert μ} (law : smoothLaw e)
    (hF : ∀ n, Continuous (F n)) (hU : ∀ n, Continuous (U n))
    (hd : ∀ n g, HasDerivAt (fun t : ℝ => F n (g * e.exp (t • X))) (U n g) 0) :
    D law X (paired ν F hF) = paired ν U hU := by
  funext n
  apply LinearMap.ext
  intro φ
  rw [D_apply]
  exact (by_parts law ν (hF n) (hU n) X (hd n) φ).symm

end QINilpotent.PaperI.Areas
