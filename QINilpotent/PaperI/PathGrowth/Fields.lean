module

public import QINilpotent.PaperI.PathGrowth.Holder

/-! Testing finite-dimensional fields by linear functionals avoids choosing norms on intermediate quotients. -/
@[expose] public section
namespace QINilpotent.PaperI.Detection
open Module Set
open Mark Scaling Filter Topology MeasureTheory
open scoped ENNReal Pointwise

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {r : I → ℝ} {a b : ℝ} {f g : I → Ω → ℝ}
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {x y : I → Ω → E} {z : I → Ω → F}

def Growth (μ : Measure Ω) (r : I → ℝ) (a : ℝ) (x : I → Ω → E) :=
  ∀ l : Dual ℝ E, WithPower μ r a (fun i ω => l (x i ω))

namespace Growth

theorem zero : Growth μ r a (fun _ _ => (0 : E)) := by
  intro l
  simp only [map_zero]
  exact WithPower.zero

theorem raise (h : Growth μ r a x) (le : a ≤ b) : Growth μ r b x :=
  fun l => (h l).raise le

theorem congr (h : Growth μ r a x) (eq : ∀ i, x i =ᵐ[μ] y i) : Growth μ r a y :=
  fun l => (h l).congr fun i => (eq i).mono fun _ he => congrArg l he

theorem move (h : Growth μ r a x) {J : Type*} {s : J → ℝ} (t : J → I)
    (le : ∀ j, r (t j) ≤ s j) : Growth μ s a (fun j => x (t j)) :=
  fun l => (h l).move t le

theorem shift (h : Growth μ r a x) {σ : I → Ω → Ω}
    (mp : ∀ i, MeasurePreserving (σ i) μ μ) :
    Growth μ r a (fun i ω => x i (σ i ω)) := fun l => (h l).shift mp

theorem linear (h : Growth μ r a x) (A : E →ₗ[ℝ] F) :
    Growth μ r a (fun i ω => A (x i ω)) := fun l => h (l.comp A)

theorem scale (h : Growth μ r a x) (c : ℝ) :
    Growth μ r a (fun i ω => c • x i ω) := by
  intro l
  simp only [map_smul,smul_eq_mul]
  exact (h l).scale c

theorem add (h : Growth μ r a x) (k : Growth μ r a y) :
    Growth μ r a (fun i ω => x i ω + y i ω) := by
  intro l
  simp only [map_add]
  exact (h l).add (k l)

theorem sub (h : Growth μ r a x) (k : Growth μ r a y) :
    Growth μ r a (fun i ω => x i ω - y i ω) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using h.add (k.scale (-1))

end Growth

end QINilpotent.PaperI.Detection
