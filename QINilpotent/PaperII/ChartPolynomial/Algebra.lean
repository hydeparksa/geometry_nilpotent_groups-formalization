module

public import QINilpotent.PaperII.ChartPolynomial.Analytic
public import QINilpotent.PaperII.Polynomial.Order

/-! Polynomial functions in exponential coordinates. Vector spaces
of operators only need their linear structure. -/
@[expose] public section
namespace QINilpotent.PaperII.ChartPolynomial
open Module NNReal MeasureTheory Measure Filter Topology Metric Set
open scoped ContDiff

variable {G L E Z U V : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup Z] [Module ℝ Z]
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    {p q : G → E} {r : G → ℝ} {a : G → Z}

def IsPoly (e : ExpChart G L) (p : G → E) : Prop := PolynomialMap (p ∘ e.exp)

theorem IsPoly.const (e : ExpChart G L) (v : E) : IsPoly e (fun _ => v) :=
  PolynomialMap.const _

theorem IsPoly.add (h : IsPoly e p) (k : IsPoly e q) : IsPoly e (fun x => p x + q x) :=
  PolynomialMap.add h k

theorem IsPoly.sub (h : IsPoly e p) (k : IsPoly e q) : IsPoly e (fun x => p x - q x) :=
  PolynomialMap.sub h k

theorem IsPoly.map (h : IsPoly e p) (A : E →ₗ[ℝ] Z) :
    IsPoly e (fun x => A (p x)) := PolynomialMap.map h A

theorem IsPoly.smul (h : IsPoly e r) (k : IsPoly e p) :
    IsPoly e (fun x => r x • p x) := PolynomialMap.smul h k

theorem IsPoly.bilinear (h : IsPoly e p) (k : IsPoly e a) (A : E →ₗ[ℝ] Z →ₗ[ℝ] U) :
    IsPoly e (fun x => A (p x) (a x)) := PolynomialMap.bilinear h k A

theorem IsPoly.eval {d : G → V →ₗ[ℝ] Z} (h : IsPoly e d) (v : V) :
    IsPoly e (fun x => d x v) := h.map (LinearMap.applyₗ v)

theorem IsPoly.sum {ι : Type*} (s : Finset ι) {p : ι → G → E}
    (m : ∀ j ∈ s, IsPoly e (p j)) : IsPoly e (fun x => ∑ j ∈ s, p j x) :=
  PolynomialMap.sum s (u := fun j => p j ∘ e.exp) m

theorem IsPoly.pi {ι : Type*} [Fintype ι] {Y : ι → Type*}
    [∀ j, AddCommGroup (Y j)] [∀ j, Module ℝ (Y j)] {p : G → (j : ι) → Y j}
    (m : ∀ j, IsPoly e (fun x => p x j)) : IsPoly e p :=
  PolynomialMap.pi m

theorem IsPoly.of_basis {ι : Type*} [Fintype ι] (b : Basis ι ℝ E)
    (m : ∀ j, IsPoly e (fun x => b.coord j (p x))) : IsPoly e p := by
  have t : p = fun x => ∑ j, b.coord j (p x) • b j :=
    funext fun x => (b.sum_repr (p x)).symm
  rw [t]
  exact .sum _ fun j _ => (m j).smul (.const _ _)

theorem IsPoly.of_eval [FiniteDimensional ℝ V] {d : G → V →ₗ[ℝ] Z}
    (m : ∀ v, IsPoly e (fun x => d x v)) : IsPoly e d := by
  let b := finBasis ℝ V
  have h : IsPoly e (fun x j => d x (b j)) := .pi fun j => m (b j)
  have t : d = fun x => b.constr ℝ (fun j => d x (b j)) := by
    funext x
    apply b.ext
    intro j
    rw [b.constr_basis]
  rw [t]
  exact h.map (b.constr ℝ).toLinearMap

theorem IsPoly.chart {p : L → E} (e : ExpChart G L) (h : PolynomialMap p) :
    IsPoly e (p ∘ e.exp.symm) := by
  simpa only [IsPoly,Function.comp_def,e.exp.symm_apply_apply] using! h

end QINilpotent.PaperII.ChartPolynomial
