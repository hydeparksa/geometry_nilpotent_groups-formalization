module

public import QINilpotent.PaperII.ExtraPair.HighestDual

/-! The input to the extra-pair construction is a simple system in the even part and a highest vector in the odd part. -/
@[expose] public section
namespace QINilpotent.PaperII.PeriodicModel
open Module Set LieAlgebra
open Serre

variable {K ι L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [DecidableEq ι]
    {A : Datum ι} {s : Chevalley K A L} {D : Pair K L} {o : ι} {i j : Node o}
    {d : ι → ℤ} {u v : Positive K A} {x y z a b : L} {n m : ℤ}
attribute [local instance 100] LieRing.ofAssociativeRing
variable {r : Chevalley K (A.base o) L}

structure Highest (D : Pair K L) (r : Chevalley K (A.base o) L) (x : L) : Prop where
  ordinary : r.generated.toSubmodule = D.k
  regular : ∀ i, r.H i ≠ 0
  marked : ∃ i : Node o, A.bond i.val o ≠ 0
  mem : x ∈ D.P
  ne : x ≠ 0
  high : ∀ i, ⁅r.Y i,x⁆ = 0
  weight : ∀ i, ⁅r.H i,x⁆ = -(A.bond i.val o : K) • x

namespace Highest
variable (h : Highest D r x)
include h

theorem letter (i : Node o) : r.X i ∈ D.k := by rw [← h.ordinary]; exact r.X_mem i

theorem opposite (i : Node o) : r.Y i ∈ D.k := by rw [← h.ordinary]; exact r.Y_mem i

theorem toral (i : Node o) : r.H i ∈ D.k := by rw [← h.ordinary]; exact r.H_mem i

theorem adjoint : (r.map (ad K L)).Simple D.P where
  stable := ⟨fun i _ m => D.kp (h.letter i) m,fun i _ m => D.kp (h.opposite i) m⟩
  minimal N m t n := by
    refine D.simple N m ?_ n
    intro z b
    rw [← h.ordinary] at b
    exact r.internal.invariant (r.map (ad K L)) (ρ := (ad K L).comp r.generated.incl)
      r.internal_generates ⟨fun _ => rfl,fun _ => rfl⟩ t ⟨z,b⟩

theorem unmarked [CharZero K] [FiniteDimensional K L] (z : A.bond i.val o = 0) :
    ⁅r.X i,x⁆ = 0 := by
  have t := (r.map (ad K L)).power_zero (n := 0) (u := x) (i := i)
    (by change ⁅r.H i,x⁆ = _; rw [h.weight,z]) (h.high i)
  rw [zero_add,pow_one] at t
  exact t

theorem lowered [CharZero K] (p : A.bond i.val o ≠ 0) : ⁅r.X i,x⁆ ≠ 0 := by
  intro t
  have e := leibniz_lie (r.X i) (r.Y i) x
  rw [h.high,lie_zero,r.xy,ite_eq_left rfl,h.weight,t,lie_zero,add_zero] at e
  exact smul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr p)) h.ne e.symm

end Highest

structure Opposite (D : Pair K L) (r : Chevalley K (A.base o) L) (x y : L) : Prop where
  mem : y ∈ D.P
  dual : D.T x y ≠ 0
  low : ∀ i, ⁅r.X i,y⁆ = 0
  weight : ∀ i, ⁅r.H i,y⁆ = (A.bond i.val o : K) • y

theorem Highest.dual [Fintype ι] [CharZero K] [FiniteDimensional K L]
    (h : Highest D r x) (p : PositiveDatum (A.base o)) :
    ∃ y, Opposite D r x y := by
  let t := r.map (ad K L)
  let w (i : Node o) := -(A.bond i.val o : K)
  obtain ⟨φ,n,b⟩ := highest_dual t p h.adjoint h.mem h.ne
    ((t.mem_origin (wt := w)).mpr h.weight) h.high
  let y := ((D.T.restrict D.P).toDual D.regularP).symm (φ.comp D.P.subtype)
  have e (z : L) (m : z ∈ D.P) : D.T y.val z = φ z :=
    LinearMap.BilinForm.apply_toDual_symm_apply (hB := D.regularP) (φ.comp D.P.subtype) ⟨z,m⟩
  refine ⟨y.val,y.property,by rwa [D.symm,e _ h.mem],?_,?_⟩
  · intro i
    refine D.eq_of_trace D.regularP (D.kp (h.letter i) y.property) D.P.zero_mem ?_
    intro z m
    rw [← neg_inj,← D.skew,e _ (D.kp (h.letter i) m),map_zero,LinearMap.zero_apply,neg_zero]
    exact (b i z m).1
  intro i
  refine D.eq_of_trace D.regularP (D.kp (h.toral i) y.property) (D.P.smul_mem _ y.property) ?_
  intro z m
  rw [← neg_inj,← D.skew,e _ (D.kp (h.toral i) m),map_smul,LinearMap.smul_apply,
    e _ m,smul_eq_mul,← neg_mul]
  exact (b i z m).2

end QINilpotent.PaperII.PeriodicModel
