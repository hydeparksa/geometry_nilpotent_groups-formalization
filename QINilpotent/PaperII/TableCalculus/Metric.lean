module

public import QINilpotent.PaperII.ActualWeights.Entrance

/-! The integral symmetriser and the squared length of a multidegree. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Set LieAlgebra
open Serre

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {A : Datum ι}
    {a b : ι → ℤ} {o l : ι} {r : ℤ}

structure IntegralScale (A : Datum ι) [DecidableEq ι] where
  size : ι → ℤ
  positive : ∀ i, 0 < size i
  symmetric : ∀ i j, size i * A.entry i j = size j * A.entry j i

namespace IntegralScale
variable (q : IntegralScale A)

noncomputable def real : Symmetriser A where
  scale i := (q.size i : ℝ)
  pos i := by exact_mod_cast q.positive i
  symm i j := by exact_mod_cast q.symmetric i j

def norm (a : ι → ℤ) := ∑ i, a i * (q.size i * mark A i a)

theorem cast (a : ι → ℤ) : q.real.sq a = (q.norm a : ℝ) := by
  rw [Symmetriser.expand,norm]
  push_cast
  rfl

theorem reflect_eq (a : ι → ℤ) (i : ι) : q.norm (reflect A i a) = q.norm a := by
  have t := q.real.sq_reflect i a
  rw [q.cast,q.cast] at t
  exact_mod_cast t

theorem simple_eq (i : ι) : q.norm (unit i) = 2 * q.size i := by
  have t := q.real.sq_unit i
  rw [q.cast] at t
  change _ = 2 * (q.size i : ℝ) at t
  exact_mod_cast t

theorem positive_real (h : slice ℝ A a ≠ ⊥) (p : 0 < q.norm a) :
    RealDegree A a :=
  q.real.real h (by rw [q.cast]; exact_mod_cast p)

theorem bound (h : slice ℝ A a ≠ ⊥) (w : ∀ i, 2 * q.size i ≤ r) (p : 0 ≤ r) :
    q.norm a ≤ r := by
  have v := q.real.bound h (b := (r:ℝ)) (by exact_mod_cast p) (fun i => by
    change 2 * (q.size i : ℝ) ≤ _
    exact_mod_cast w i)
  rw [q.cast] at v
  exact_mod_cast v

end IntegralScale

end QINilpotent.PaperII.Higher
