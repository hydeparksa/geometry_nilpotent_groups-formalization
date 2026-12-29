module

public import QINilpotent.PaperI.PathGrowth.Short

/-! Two half paths, with the origin of the second moved to the end of the first. -/
@[expose] public section
namespace QINilpotent.PaperI.Detection
open Module Set
open Mark Scaling Filter Topology MeasureTheory
open scoped ENNReal Pointwise

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {r : I → ℝ} {a b : ℝ} {f g : I → Ω → ℝ}
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {x y : I → Ω → E} {z : I → Ω → F}

structure Bisection (μ : Measure Ω) (I : Type*) where
  size : I → ℝ
  nonneg : ∀ i, 0 ≤ size i
  left : I → I
  right : I → I
  first : ∀ i, size (left i) ≤ size i / 2
  second : ∀ i, size (right i) ≤ size i / 2
  shift : I → Ω → Ω
  mp : ∀ i, MeasurePreserving (shift i) μ μ

variable (D : Bisection μ I)

def Bisection.before (x : I → Ω → E) (i : I) := x (D.left i)

def Bisection.after (x : I → Ω → E) (i : I) (ω : Ω) := x (D.right i) (D.shift i ω)

def Bisection.defect (x : I → Ω → E) (i : I) (ω : Ω) :=
  x i ω - (D.before x i ω + D.after x i ω)

variable {D}

theorem Growth.before (h : Growth μ D.size a x) : Growth μ D.size a (D.before x) :=
  h.move D.left fun i => (D.first i).trans (half_le_self (D.nonneg i))

theorem Growth.after (h : Growth μ D.size a x) : Growth μ D.size a (D.after x) :=
  (h.move (s := D.size) D.right fun i =>
    (D.second i).trans (half_le_self (D.nonneg i))).shift D.mp

end QINilpotent.PaperI.Detection
