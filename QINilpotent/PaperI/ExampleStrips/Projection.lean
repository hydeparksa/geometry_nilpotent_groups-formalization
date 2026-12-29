module

public import QINilpotent.PaperI.ExampleStrips.Calculus

/-! Transfer of linear relations, periods and directional derivatives from a strip to the sample space. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Strips
open Module Set Filter Topology
open Heis Contact Paths MeasureTheory Cuts Mark Real
open Threshold.Strips (Law)
open scoped RealInnerProductSpace ENNReal NNReal

namespace Pattern
variable (P : Pattern)

variable {f g : Plane → ℝ}

theorem add (k : ℕ) (h : Strip f) (w : Strip g) :
    P.packet k (fun p => f p + g p) = P.packet k f + P.packet k g := by
  apply Lp.ext
  filter_upwards [P.packet_ae k (h.add w),P.packet_ae k h,P.packet_ae k w,
    Lp.coeFn_add (P.packet k f) (P.packet k g)] with ω a b c d
  rw [a,d,Pi.add_apply,b,c]
  by_cases e : P.L.k ω = k <;> simp [read,e]

theorem sub (k : ℕ) (h : Strip f) (w : Strip g) :
    P.packet k (fun p => f p - g p) = P.packet k f - P.packet k g := by
  apply Lp.ext
  filter_upwards [P.packet_ae k (h.sub w),P.packet_ae k h,P.packet_ae k w,
    Lp.coeFn_sub (P.packet k f) (P.packet k g)] with ω a b c d
  rw [a,d,Pi.sub_apply,b,c]
  by_cases e : P.L.k ω = k <;> simp [read,e]

theorem scale (k : ℕ) (h : Strip f) (r : ℝ) :
    P.packet k (fun p => r * f p) = r • P.packet k f := by
  apply Lp.ext
  filter_upwards [P.packet_ae k (h.scale r),P.packet_ae k h,Lp.coeFn_smul r (P.packet k f)]
    with ω a b d
  rw [a,d,Pi.smul_apply,b]
  by_cases e : P.L.k ω = k <;> simp [read,e]

theorem horizontal (k : ℕ) (h : Strip f) (t : ℝ) :
    ⇑(P.L.S.T (e.exp (t • X)) (P.packet k f)) =ᵐ[P.L.μ]
      P.read k (fun p => f (p.1+t/R k,p.2)) := by
  apply (P.T.translate (P.packet_ae k h) (e.exp (t • X))).trans
  refine ae_of_all _ fun ω => ?_
  change P.read _ _ (P.L.shift (e.exp (t • X)) _) = _
  rw [P.near (by simp) _ h]
  simp [read,expX,div_eq_inv_mul,phase]

theorem period (k : ℕ) (h : Strip f) :
    P.L.S.T (e.exp ((2*π*R k) • X)) (P.packet k f) = P.packet k f := by
  apply Lp.ext
  refine (P.horizontal k h _).trans ?_
  simp only [mul_div_cancel_right₀ _ (pos k).ne',h.period _ _]
  exact (P.packet_ae k h).symm

theorem hasD (k : ℕ) (h : Strip f) (v : V) :
    P.L.S.HasD e v (R k • P.packet k f) (P.packet k (fun p => fderiv ℝ f p v.1)) := by
  rw [← P.scale k h]
  refine System.Along.hasD (T := P.T) ?_ (P.signal k (h.scale _))
    (P.signal k (direction _ h))
  intro ω
  have he (ω : P.L.Ω) : P.read k (fun p => R k * f p) ω = R k • P.read k f ω := by
    by_cases hn : P.L.k ω = k <;> simp [read,hn]
  simp only [he]
  exact P.derivative k h ω v

end Pattern

end QINilpotent.PaperI.Examples.Strips
