module

public import QINilpotent.PaperI.MovingSmooth.Derivative

/-! A small calculus of continuous left derivatives, including integration by parts against a compact test. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric Measure
open scoped NNReal

variable {X W : Type*} [Group X] [MetricSpace X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {a : ExpChart X W}

structure Directional (a : ExpChart X W) (v : W) (f g : X → ℝ) : Prop where
  cont : Continuous f
  deriv : Continuous g
  along : ∀ x : X, HasDerivAt (fun t : ℝ => f (x * a.exp (t • v))) (g x) 0

namespace Directional
variable {v : W} {f g h k : X → ℝ} (p : Directional a v f g) (q : Directional a v h k)

theorem const (a : ExpChart X W) (v : W) (c : ℝ) :
    Directional a v (fun _ => c) (fun _ => 0) :=
  ⟨continuous_const,continuous_const,fun _ => hasDerivAt_const _ _⟩

include p

theorem line (x : X) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (x * a.exp (s • v))) (g (x * a.exp (t • v))) t := by
  let y := x * a.exp (t • v)
  have he : HasDerivAt (fun r : ℝ => f (y * a.exp (r • v))) (g y) (t-t) := by
    rw [sub_self]
    exact p.along _
  have hh := he.comp_sub_const t t
  simpa only [y,mul_assoc,← a.line,add_sub_cancel] using! hh

theorem scale (s : ℝ) :
    Directional a v (fun x => s * f x) (fun x => s * g x) :=
  ⟨continuous_const.mul p.cont, continuous_const.mul p.deriv,
    fun x => (p.along x).const_mul s⟩

theorem sub (q : Directional a v h k) :
    Directional a v (fun x => f x - h x) (fun x => g x - k x) :=
  ⟨p.cont.sub q.cont,p.deriv.sub q.deriv,fun x => (p.along x).sub (q.along x)⟩

theorem mul (q : Directional a v h k) :
    Directional a v (fun x => f x * h x) (fun x => g x * h x + f x * k x) where
  cont := p.cont.mul q.cont
  deriv := (p.deriv.mul q.cont).add (p.cont.mul q.deriv)
  along x := by
    simpa only [zero_smul,a.zero,mul_one,Pi.mul_def] using! (p.along x).mul (q.along x)

theorem integrate [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsHaarMeasure μ] [IsTopologicalGroup X] [IsMulRightInvariant μ]
    (law : smoothLaw a) (φ : Kernel a) :
    test μ φ g = -test μ (testField law univ v φ) f := by
  let F : C(X,ℝ) := ⟨f,p.cont⟩
  let G : C(X,ℝ) := ⟨g,p.deriv⟩
  have he := regular_derivative μ law v (f := F) (g := G) p.line
  have eq := LinearMap.congr_fun he φ
  rw [weakField_apply,regular_apply,regular_apply,← Complex.ofReal_neg,
    Complex.ofReal_inj] at eq
  exact eq.symm

end Directional

end QINilpotent.PaperI.Moving
