module

public import QINilpotent.PaperII.SerreGrading.Ray

/-! Each homogeneous component has its prescribed eigenvalue for every choice of labels. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra

variable {K ι L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    {i j k : ι} {x y z : L} {n m : ℕ} {a b : ℤ}
    {A : Datum ι}
    {u v w : Positive K A} {D : LieDerivation K (Positive K A) (Positive K A)}
    [DecidableEq ι] {d e f : ι → ℤ}
variable [Fintype ι]

def evalLabel (r : ι → K) (d : ι → ℤ) := ∑ i, (d i : K) * r i

omit [DecidableEq ι] in
theorem eval_add (r : ι → K) (d e : ι → ℤ) :
    evalLabel r (d+e) = evalLabel r d + evalLabel r e := by
  simp [evalLabel,add_mul,Finset.sum_add_distrib]

theorem eval_unit (r : ι → K) (i : ι) : evalLabel r (unit i) = r i := by
  unfold evalLabel
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ n
    simp [n]
  · simp

theorem Word.graded (r : ι → K) (h : Word (gen K A) d u) :
    grading K A r u = evalLabel r d • u := by
  induction h with
  | letter i => rw [grading_gen,eval_unit]
  | bracket _ _ hx hy => rw [eigen_lie hx hy,eval_add]

theorem graded (r : ι → K) (h : u ∈ slice K A d) :
    grading K A r u = evalLabel r d • u := by
  refine Submodule.span_induction (p := fun v _ => grading K A r v = evalLabel r d • v)
    (fun _ m => Word.graded r m) ?_ ?_ ?_ h
  · rw [map_zero,smul_zero]
  · intro x y _ _ hx hy
    rw [map_add,hx,hy,smul_add]
  · intro t x _ h
    rw [map_smul,h,smul_comm]

def mark (A : Datum ι) (i : ι) (d : ι → ℤ) := ∑ j, d j * A.entry i j

theorem marked (i : ι) (h : u ∈ slice K A d) :
    axis K A i u = (mark A i d : K) • u := by
  unfold axis
  rw [graded _ h]
  simp [mark,evalLabel]

theorem counted (i : ι) (h : u ∈ slice K A d) :
    grading K A (Pi.single i 1) u = (d i : K) • u := by
  rw [graded _ h,evalLabel,Finset.sum_eq_single i]
  · simp
  · intro j _ n
    simp [n]
  · simp

end QINilpotent.PaperII.Serre
