module

public import QINilpotent.PaperI.ExampleLaw.Marked
public import QINilpotent.PaperI.ThresholdFlag.Heis
public import QINilpotent.PaperI.ThresholdFlag.Bounds

/-! At a fixed cut it suffices to approximate three derivatives. The same estimate works for any subspace of a standard cut. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Heis
open Module Set Filter Topology
open Paths Cuts Mark MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal NNReal

open Threshold Threshold.Frequency
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]


namespace System
variable (T : System μ)

noncomputable def flag := Threshold.Heis.flag e T.S X Y Z central
  (fun g h => ⟨_,commutator g h⟩) spans

noncomputable def cuts := T.flag.cuts T.strong

theorem common : Common e T.cuts := T.flag.common T.strong C

def Covered (M : Space T.S) := ∃ j, M.W ≤ (T.cuts j).W

variable {T} {M : Space T.S} {u : Hilbert μ} {a : V → Hilbert μ}

theorem pointwise_bound {j : ℕ} (h : u ∈ (T.cuts j).W)
    (d : ∀ v, T.S.HasD e v u (M.P (a v))) :
    ‖u‖ ≤ ∑ i, factor * radius j * ‖a (T.flag.X i)‖ := by
  have he := (T.cuts j).eq h
  rw [cuts,T.flag.proj] at he
  rw [← he]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  let B := T.flag.band T.strong j i
  have hi := B.inverse (radius_pos j) (B.piece.mem u) ((d (T.flag.X i)).proj B.piece)
  exact hi.trans (mul_le_mul_of_nonneg_left
    ((proj_norm _ _).trans (proj_norm _ _)) (mul_nonneg factor_pos.le (radius_pos j).le))

theorem Covered.tendsto (h : T.Covered M) (hu : u ∈ M.W)
    (d : ∀ v, T.S.HasD e v u (M.P (a v)))
    {b : ℕ → Hilbert μ} {p : ℕ → V → Hilbert μ}
    (hd : ∀ n v, T.S.HasD e v (b n) (p n v)) (lim : ∀ v, Tendsto (fun n => p n v) atTop (𝓝 (a v))) :
    Tendsto (fun n => M.P (b n)) atTop (𝓝 u) := by
  obtain ⟨j,hj⟩ := h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have bd (n : ℕ) := pointwise_bound (T := T) (M := M) (a := fun v => p n v-a v)
    (hj (M.W.sub_mem (M.mem (b n)) hu)) (fun v => by
      rw [map_sub]
      exact ((hd n v).proj M).sub (d v))
  refine squeeze_zero (fun _ => norm_nonneg _) bd ?_
  have h0 (i : Fin 3) : Tendsto (fun n => factor * radius j * ‖p n (T.flag.X i) - a (T.flag.X i)‖)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_iff_norm_sub_tendsto_zero.mp (lim (T.flag.X i))).const_mul (factor * radius j)
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => h0 i)

end System


end QINilpotent.PaperI.Examples.Heis
