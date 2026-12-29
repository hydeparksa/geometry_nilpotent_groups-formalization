module

public import QINilpotent.PaperI.EstimateOperator.Change
public import QINilpotent.PaperI.EstimateRockland.Kernel

/-! Left invariance and the injectivity condition of Fischer and
Ruzhansky, Definition 2.7. Smooth vectors are defined by their orbit maps. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff SchwartzMap

namespace Operator
open FreeAlgebra (lift lift_ι_apply)
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [FiniteDimensional ℝ L] [IsTopologicalGroup G] {c : ℕ}
    (C : CentralFiltration e c) {ι : Type*} (X : ι → L)

def LeftInvariant (P : Operator ι) : Prop :=
  ∀ y : L, ∀ {f g : 𝓢(L, ℝ)}, (∀ x, f x = g (e.product (y,x))) →
    ∀ x, onS C X P f x = onS C X P g (e.product (y,x))

theorem invariant (P : Operator ι) : LeftInvariant C X P := by
  intro y f g h
  induction P using FreeAlgebra.induction generalizing f g with
  | grade0 t =>
    rw [AlgHom.commutes,Algebra.algebraMap_eq_smul_one]
    exact fun x => congrArg (t • ·) (h x)
  | grade1 i =>
    rw [onS_letter]
    intro x
    have d := leftS_at C (X i) f x
    simp_rw [h,← prod_assoc] at d
    exact d.unique (leftS_at C (X i) g (e.product (y,x)))
  | mul P Q ih jh =>
    rw [map_mul]
    exact ih (jh h)
  | add P Q ih jh =>
    intro x
    simp only [map_add,add_apply,ih h,jh h]

universe u

/-- Injectivity in every nontrivial irreducible unitary representation.
The action of a real word is the product of the derived letters on the
common space of smooth vectors. -/
def Rockland (law : smoothLaw e) (P : Operator ι) : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (π : Unitary G E), π.Irreducible → π.NontrivialAction →
    ∀ x : π.vectors e, lift ℝ (fun j => π.derived law (X j)) P x = 0 → x = 0

end Operator

end QINilpotent.PaperI.Estimates
