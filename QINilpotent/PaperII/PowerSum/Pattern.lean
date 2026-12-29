module

public import QINilpotent.PaperII.PowerSum.Zero

/-! The finite fibre gives a finite list of branch labels and
signs. Keeping repetitions handles arbitrary multiplicities and
makes countability immediate. -/
@[expose] public section
namespace QINilpotent.PaperII.PowerSum
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible
open QINilpotent.PaperII.Fibres ChartPolynomial FiniteType
open QINilpotent.PaperII.Moments
open PlaneCR

variable {ι : Type*} {j : ι} {b c : ι → ℂ} {m : ℕ → ℂ} {n : ℂ}

def Pattern (ι : Type*) := Σ n : ℕ, Fin n → ι × range Crossing.sign

instance [Countable ι] : Countable (Pattern ι) := by
  have : Countable (range Crossing.sign) := Crossing.signs.to_subtype
  unfold Pattern
  infer_instance

namespace Pattern
variable (q : Pattern ι)

abbrev size (q : Pattern ι) : ℕ := q.1

def indices (k : Fin q.size) : ι := (q.2 k).1

noncomputable def signs (k : Fin q.size) : ℂ := (q.2 k).2.val

noncomputable def moment (b : ι → ℂ) (k : ℕ) :=
  ∑ i, b (q.indices i) ^ k * q.signs i

noncomputable def mass (b : ι → ℂ) := atZero q.signs (b ∘ q.indices)

theorem same_mass (u : ∀ i, b i = 0 ↔ i = j) (v : ∀ i, c i = 0 ↔ i = j) :
    q.mass b = q.mass c := by
  classical
  simp only [mass,atZero,Function.comp_apply,u,v]

theorem determine (r : Pattern ι) (h : ∀ k, q.moment b k = r.moment b k) :
    q.mass b = r.mass b :=
  Equal.atZero_eq (p := b ∘ q.indices) (q := b ∘ r.indices) h

end Pattern

def Matches (b : ι → ℂ) (j : ι) (m : ℕ → ℂ) (n : ℂ) : Prop :=
  (∀ i, b i = 0 ↔ i = j) ∧
  ∃ q : Pattern ι, (∀ k, m k = q.moment b k) ∧ n = q.mass b

end QINilpotent.PaperII.PowerSum
