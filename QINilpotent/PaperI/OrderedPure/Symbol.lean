module

public import QINilpotent.PaperI.OrderedPure.System

/-! Vanishing on the distinguished frequencies kills all the regular
coordinates. At a nonzero remaining frequency the second readings then
vanish as well. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Ordered

variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    [Fintype ι] [DecidableEq ι] {F : Transport.Frame T ι}
    {α : Type*}
open Traces Scaling Transport
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} [IsTopologicalGroup G]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [MeasurableSpace L] {ν : Measure L}
    {H : Stratified e δ i c} {v : Basis α ℝ V}
variable {r : ι} {A : PureList r α} {u K : Rest r → Family e μ}

namespace Pure

variable (h : Pure H v ν F A u K)
include h

theorem injective (χ : α → ℂ) (ne : χ ≠ 0) (pzero : ∀ l, χ (A.p l) = 0)
    (z : Rest r ⊕ Rest r → ℂ)
    (pair : Matches H v ν (grade r) (Sum.elim u K) χ z) : z = 0 := by
  have reg_zero (j : Rest r) : z (reg j) = 0 := by
    have eq : χ (A.p j) * z (pot j) - z (reg j) = 0 :=
      pair ((Pair.first (A.p j) (pot j) rfl).sub (Pair.scalar (reg j) rfl)) (h.projection j)
    rw [pzero,zero_mul,sub_eq_zero] at eq
    exact eq.symm
  have pot_zero (j : Rest r) : z (pot j) = 0 := by
    obtain ⟨a,ha⟩ : ∃ a, χ a ≠ 0 := Function.ne_iff.mp ne
    refine (mul_eq_zero.mp ?_).resolve_left ha
    rcases A.cover a with rfl | rfl | ⟨l,rfl⟩
    · have eq : χ A.x * z (pot j) - (∑ l, coefficient F j l • z (reg l)) = 0 :=
        pair ((Pair.first A.x (pot j) rfl).sub
          (Pair.combination reg (fun _ => rfl) _)) (h.original j)
      simpa only [reg_zero,smul_zero,Finset.sum_const_zero,sub_zero] using eq
    · have eq : χ A.y * z (pot j) - z (reg j) = 0 :=
        pair ((Pair.first A.y (pot j) rfl).sub (Pair.scalar (reg j) rfl)) (h.unit j)
      rwa [reg_zero,sub_zero] at eq
    exact (ha (pzero l)).elim
  exact funext fun a => Sum.rec (motive := fun a => z a = 0) reg_zero pot_zero a

variable [FiniteDimensional ℝ L] [BorelSpace L] [IsAddHaarMeasure ν] [Finite α]

theorem regular (j : Rest r)
    (powers : ∀ l, u j ∈ torsion (squareCosts μ) H ν (i (v (A.p l)))) :
    High (Square μ) ν (u j) :=
  eliminate_coordinate A.p h.injective (reg j) powers

end Pure

end Ordered

end QINilpotent.PaperI
