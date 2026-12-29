module

public import QINilpotent.PaperI.AuditAngular.Theorem
public import QINilpotent.PaperI.ThresholdCuts.Theorem

/-! The complete nonconstant periodic summand is retained as soon as the strip width lies below the threshold scale. -/
@[expose] public section
namespace QINilpotent.PaperI.Threshold.Strips.Law
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

open Mark Examples.Heis Frequency Real
variable {R : ℕ → ℝ} (L : Law R) {i j : ℕ}

theorem zero_period {u : Hilbert L.μ} (h : u ∈ (L.modes i).W) :
    mean L.strong e X (π * R i) u = 0 := by
  have he := L.primitive_period h (-(π*R i))
  rw [period,show -(π*R i) + 2*π*R i = π*R i by ring] at he
  rw [Frequency.mean_apply,he,sub_self,smul_zero]

theorem periodic_gap (ge : ∀ i, 1 ≤ R i) (i : ℕ) :
    Angular.Gap e L.S X (L.modes i) := by
  obtain ⟨k,_,b⟩ := scale_exists R (i+1)
  have f : (L.modes i).W ≤ (L.flag.band L.strong k 1).piece.W := by
    intro u hu
    have hh := (L.standard k).eq (L.retain ge k (b _ (Nat.lt_succ_self _)) hu)
    rw [standard,L.flag.single L.strong k 1 (L.modes_le i hu)] at hh
    exact hh ▸ (L.flag.band L.strong k 1).piece.mem u
  exact (Angular.band_gap _ (radius_pos k)).sub f

theorem sharp_retain (ge : ∀ i, 1 ≤ R i) (h : R i < radius j) :
    (L.modes i).W ≤ (L.standard j).W := by
  intro u hu
  let B := L.flag.band L.strong j 1
  let V := (L.modes i).meet B.piece.perp
  have hx : u - B.piece.P u ∈ V.W :=
    ⟨(L.modes i).W.sub_mem hu (L.maps i _ hu),B.piece.rest _⟩
  have hz : u - B.piece.P u = 0 := by
    by_contra ht
    obtain ⟨p,hp⟩ := Angular.active ((L.periodic_gap ge i).sub (V := V) inf_le_left) L.strong hx ht
    have low := hp.lower (radius_pos j) (fun x hx => B.below x (L.modes_le i hx.1) hx.2)
    have high := hp.period (zero_lt_one.trans_le (ge i)) (fun _ hx => L.zero_period (i := i) hx.1)
    exact (not_le_of_gt h) (low.trans high)
  exact (sub_eq_zero.mp hz).symm ▸ L.flag.below L.strong j 1 (B.piece.mem u)

end QINilpotent.PaperI.Threshold.Strips.Law
