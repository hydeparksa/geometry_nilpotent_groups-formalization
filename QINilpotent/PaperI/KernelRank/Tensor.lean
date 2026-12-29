module

public import QINilpotent.PaperI.KernelRank.Sum
public import QINilpotent.Common.Triple
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The pencil of scalar measurements in the first slot and its
maximal-rank locus. Testing the last two arguments on a fixed basis
preserves the first kernel. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set Module Filter Topology


namespace Kernels

variable {U Z : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup Z] [Module ℝ Z] (T : Triple U Z)

noncomputable def slice (q : Dual ℝ Z) : Triple U ℝ where
  T := {
    toFun x := (T.T x).compr₂ q
    map_add' x y := by ext; simp
    map_smul' t x := by ext; simp }
  skew x y z := by
    change q (T.T x y z) = -q (T.T x z y)
    rw [T.skew,map_neg]
  cyclic x y z := by
    have h := congrArg q (T.cyclic x y z)
    rw [map_add,map_add,map_zero] at h
    exact h

theorem slice_eval (q : Dual ℝ Z) (x y z : U) : (slice T q).T x y z = q (T.T x y z) := rfl

theorem first_le (q : Dual ℝ Z) : T.first ≤ (slice T q).first := by
  intro x hx
  exact (slice T q).mem_first.mpr fun y z => by rw [slice_eval,T.mem_first.mp hx,map_zero]

variable [FiniteDimensional ℝ U]

abbrev Points (U : Type*) [AddCommGroup U] [Module ℝ U] :=
  Fin (finrank ℝ U) × Fin (finrank ℝ U)

noncomputable def pencil : Dual ℝ Z →ₗ[ℝ] U →ₗ[ℝ] (Points U → ℝ) where
  toFun q := {
    toFun x a := q (T.T x (Module.finBasis ℝ U a.1) (Module.finBasis ℝ U a.2))
    map_add' x y := by ext; simp
    map_smul' t x := by ext; simp }
  map_add' q r := by ext; rfl
  map_smul' t q := by ext; rfl

abbrev Maximal (q : Dual ℝ Z) := Generic (pencil T) q

noncomputable abbrev total := pool (pencil T)

theorem slice_ker (q : Dual ℝ Z) : (slice T q).first = (pencil T q).ker := by
  ext x
  constructor
  · intro hx
    exact LinearMap.mem_ker.mpr (funext fun a => (slice T q).mem_first.mp hx _ _)
  intro hx
  apply LinearMap.mem_ker.mpr
  apply (Module.finBasis ℝ U).ext
  intro i
  apply (Module.finBasis ℝ U).ext
  intro j
  exact congrFun (LinearMap.mem_ker.mp hx) (i,j)

theorem total_le_first (h : ∀ q, Maximal T q → total T ≤ (slice T q).first) :
    total T ≤ T.first := by
  intro x hx
  apply T.mem_first.mpr
  intro y z
  apply (forall_dual_apply_eq_zero_iff ℝ _).mp
  intro l
  let eval : Dual ℝ Z →ₗ[ℝ] ℝ := {
    toFun l := l (T.T x y z)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  have kill (q : Dual ℝ Z) (hq : Maximal T q) : eval q = 0 :=
    (slice T q).mem_first.mp (h q hq hx) y z
  have he : eval = 0 := generic_ext (pencil T) kill
  change eval l = 0
  rw [he,LinearMap.zero_apply]

theorem common_of_total (h : ∀ q, Maximal T q → total T ≤ (slice T q).first)
    {q : Dual ℝ Z} (hq : Maximal T q) : (slice T q).first = T.first := by
  refine le_antisymm ?_ (first_le T q)
  rw [slice_ker]
  exact hq.ker_le.trans (total_le_first T h)

end Kernels

end QINilpotent.PaperI
