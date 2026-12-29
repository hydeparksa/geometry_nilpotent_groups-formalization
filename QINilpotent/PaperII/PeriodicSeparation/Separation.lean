module

public import QINilpotent.PaperII.PeriodicSeparation.Restriction

/-! Every non-zero vector in a layer kernel can be detected by an invariant scalar functional. -/
@[expose] public section
namespace QINilpotent.PaperII.PeriodicModel
open Module Set LieAlgebra
open Serre

variable {K ι L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [DecidableEq ι]
    {A : Datum ι} {s : Chevalley K A L} {D : Pair K L} {o : ι} {i j : Node o}
    {d : ι → ℤ} {u v : Positive K A} {x y z a b : L} {n m : ℤ}
variable [Fintype ι] {φ : Positive K A →ₗ[K] K}
variable [CharZero K] {f : Evaluation s} {C : LinearMap.BilinForm K L}
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (R : Realisation V A o) (r : R.Independent)
attribute [local instance 100] LieRing.ofAssociativeRing
include R r

theorem stationary (f : Evaluation s) (z : stratum K A o n) (k : f.map (link K A o n z) = 0) :
    (restricted K A o n).Stationary z := by
  have t : link K A o n z ∈ layer K A o n := stratum_iff.mp z.property
  intro i
  constructor
  · apply link_injective
    rw [map_zero]
    exact f.central_letter R r t k i.val
  · apply link_injective
    rw [map_zero]
    exact f.killed R r t k i.val

theorem separates (f : Evaluation s) : Separates f o := by
  intro n p u h k b
  obtain ⟨z,rfl⟩ := link_onto p h
  have m : z ≠ 0 := by intro e; exact b (by rw [e,map_zero])
  have := R.finite_stratum K r n
  let t := restricted K A o n
  obtain ⟨ψ,e,l⟩ := Chevalley.separate (R.positive_base r) t (integral K A p)
    (stationary R r f z k) m
  let j := link K A o n
  obtain ⟨g,w⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr link_injective)
  let φ := ψ.comp g
  have a : ∀ x, φ (j x) = ψ x := fun x => congrArg ψ (DFunLike.congr_fun w x)
  refine ⟨φ,⟨?_,?_⟩,fun v => e ((a z).symm.trans v)⟩
  · intro i x hx
    obtain ⟨y,rfl⟩ := link_onto p hx
    exact (a (t.X i y)).trans (l i y).1
  · intro i x hx
    obtain ⟨y,rfl⟩ := link_onto p hx
    exact (a (t.Y i y)).trans (l i y).2

end QINilpotent.PaperII.PeriodicModel
