module

public import QINilpotent.PaperI.OrderedLocal.Rows
public import QINilpotent.PaperI.OrderedPure.Exclusion

/-! The first equation closes on the other regular coordinates.
The original letter has zero coefficient in its own direction by skewness,
so the recovery does not require an estimate for that coordinate. -/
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
    {Z : Dual ℝ U →ₗ[ℝ] Family e μ} {r : ι} {A : PureList r α}
    {K : Rest r → Family e μ} {m : α → U}

theorem slot_original (F : Transport.Frame T ι) (all : ∀ i, Available F i) (l : Rest r) :
    slot T (F.e l) (F.e r) = ∑ j : Rest r, coefficient F l j • F.x j := by
  have reg (z : U) (hz : z ∈ radical T) : T.T (F.e l) z (F.e r) = 0 := by
    rw [T.skew,block_left F hz (all _) l.property,neg_zero]
  rw [slot_regular F reg]
  symm
  refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ (fun _ => rfl)
  intro j hj
  have hjr : j = r := by_contra fun he => hj ⟨⟨j,he⟩,rfl⟩
  subst j
  have hh := T.skew (F.e l) (F.e r) (F.e r)
  rw [show T.T (F.e l) (F.e r) (F.e r) = 0 by linarith,zero_smul]

theorem pure_of_rows (all : ∀ i, Available F i) (mark : A.mark F m)
    (rows : ∀ l a, High (Square μ) ν (letter H v a (K l) - Z (slot T (F.e l) (m a)))) :
    Pure H v ν F A (fun j => Z (F.x j)) K := by
  constructor
  · intro l
    have hh := rows l A.x
    rw [mark.1,slot_original F all,_root_.map_sum] at hh
    simpa only [map_smul] using hh
  · intro l
    have hh := rows l (A.p l)
    rw [mark.2.2,slot_square F _ ⟨l,all _⟩,ite_eq_left rfl] at hh
    exact hh
  · intro j l ne
    have hh := rows l (A.p j)
    have nl : l.val ≠ j.val := fun e => ne (Subtype.ext e.symm)
    rw [mark.2.2,slot_square F _ ⟨j,all _⟩,ite_eq_right nl,map_zero,sub_zero] at hh
    exact hh
  · intro l
    have hh := rows l A.y
    rw [mark.2.1,slot_unit] at hh
    exact hh

end Ordered

end QINilpotent.PaperI
