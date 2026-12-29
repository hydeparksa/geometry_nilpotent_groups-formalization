module

public import QINilpotent.PaperI.AreaLetter.Profile

/-! The physical velocity law on a letter, pulled back to a dilated list. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

open Estimates Transfer PaperII.Weak Measure

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {X : L}
    {a d u v w r s l m : ℝ} {S : Action G (Hilbert μ)} {σ : DyadicLaw G}
    {x y z : Hilbert μ} {f k : G → Hilbert μ}

structure Letter (e : ExpChart G L) (σ : DyadicLaw G) (S : Action G (Hilbert μ))
    (X : L) (a : ℝ) where
  spatial : Spatial S
  strong : S.Strong
  nonneg : 0 ≤ a
  eigen : ∀ n : ℕ, σ.linear e n X = (2^n:ℝ)^a • X

def Velocity (e : ExpChart G L) (S : Action G (Hilbert μ)) (X : L)
    (f : G → Hilbert μ) (x : Hilbert μ) :=
  ∀ g, HasDerivAt (fun t : ℝ => f (g * e.exp (t • X))) (S.T g x) 0

namespace Letter
variable (I : Letter e σ S X a)

noncomputable def flow := Flow.line e I.spatial I.strong X

theorem flow_apply (t : ℝ) (x : Hilbert μ) : I.flow.T t x = S.T (e.exp (t • X)) x := rfl

include I

theorem dilation (n : ℕ) (t : ℝ) :
    σ.act n (e.exp (t • X)) = e.exp (((2^n:ℝ)^a*t) • X) := by
  rw [← σ.linear_exp e,map_smul,I.eigen,smul_smul,mul_comm]

theorem orbit (n : ℕ) (g : G) (t : ℝ) (x : Hilbert μ) :
    shifted σ S x n (g * e.exp (t • X)) =
      S.T (σ.act n g) (I.flow.T ((2^n:ℝ)^a*t) x) := by
  rw [shifted,map_mul,I.dilation,S.mul,I.flow_apply]

theorem increment (h : Velocity e S X f x) (g : G) (t : ℝ) :
    f (g * e.exp (t • X)) = incoming S I.flow g (f g) x t := by
  have hc := I.flow.continuous x
  have he (s : ℝ) :
      HasDerivAt (along e X f g) (S.T g (I.flow.T s x)) s := by
    rw [I.flow_apply,← S.mul]
    exact line_derivative (h := fun y => S.T y x) h g s
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun s _ => he s) (((S.T g).continuous.comp hc).intervalIntegrable _ _)
  rw [(S.T g).intervalIntegral_comp_comm (hc.intervalIntegrable _ _)] at hi
  simp only [along,zero_smul,e.zero,mul_one] at hi
  exact eq_add_of_sub_eq' hi.symm

theorem profile (h : Velocity e S X f x) (n : ℕ) (g : G) (t : ℝ) :
    sample σ f n (g * e.exp (t • X)) =
      incoming S I.flow (σ.act n g) (sample σ f n g) x ((2^n:ℝ)^a*t) := by
  rw [sample,map_mul,I.dilation,I.increment h]
  rfl

end Letter

end QINilpotent.PaperI.Areas
