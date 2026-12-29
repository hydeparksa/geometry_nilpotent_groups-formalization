module

public import QINilpotent.PaperI.ExamplePacket.Defect
public import QINilpotent.PaperI.ThresholdContact.Theorem

/-! Dominated convergence gives the limiting correction. At any cut, subtracting its finite harmonic contribution leaves exactly the convergent remainder. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Pulse
open Module Set Filter Topology
open Heis Contact Real Metric MeasureTheory Paths Heis.Turn
open Contact.Waves (A smoothA)
open scoped NNReal ENNReal

open Examples.Lattice (Ω)
open Cuts Mark
open scoped RealInnerProductSpace

namespace Law
variable {P : Schedule} (L : Law P)


noncomputable def remainder (v : V) (j : ℕ) :=
  ∑' i, L.defect (L.T.cuts j) v i

theorem finite_limit (v : V) (i : ℕ) :
    ∃ c : ℝ, Tendsto (fun j => L.defect (L.T.cuts j) v i) atTop (𝓝 c) := by
  have h (x y : Hilbert L.μ) := (L.T.common.strong x).inner (𝕜 := ℝ) (tendsto_const_nhds (x := y))
  exact ⟨_,((h _ _).sub (h _ _)).add ((h _ _).sub (h _ _))⟩

theorem correction (v : V) :
    ∃ c : ℝ, Tendsto (L.remainder v) atTop (𝓝 c) := by
  obtain ⟨C,h⟩ := L.domination v
  choose x hx using L.finite_limit v
  refine ⟨∑' i, x i,tendsto_tsum_of_dominated_convergence (P.summable.mul_left C)
    hx (Eventually.of_forall fun j i => ?_)⟩
  rw [Real.norm_eq_abs]
  exact h _ _

theorem series (v : V) (j : ℕ) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, L.defect (L.T.cuts j) v i) atTop
      (𝓝 (L.remainder v j)) := by
  obtain ⟨C,h⟩ := L.domination v
  have hs : Summable (L.defect (L.T.cuts j) v) := Summable.of_norm_bounded
    (P.summable.mul_left C) (fun i => by rw [Real.norm_eq_abs]; exact h _ _)
  exact hs.hasSum.tendsto_sum_nat

noncomputable def change := Mark.initial e L.T.S e L.family.θ

def PlainAt (z : ℕ → Values Plane (Hilbert L.μ)) :=
  ∀ j, Plain e (L.T.cuts j) (L.change.original O) (z j)

theorem primitives : ∃! z, L.PlainAt z := Threshold.Contact.primitives L.marked L.T.common

theorem corrected {z : ℕ → Values Plane (Hilbert L.μ)} (hz : L.PlainAt z)
    (v : V) (hv : v.2 = 0) {j n : ℕ}
    (hn : ∀ i, R i^2 ≤ 2*π*Threshold.radius j ↔ i < n) :
    L.change.qseq O z j v =
      (∑ i ∈ Finset.range n, stride * P.a i * (mat (P.d i) v).1.1) + L.remainder v j := by
  have hh : L.T.Covered (L.T.cuts j) := ⟨j,le_rfl⟩
  apply tendsto_nhds_unique (L.profile.expansion.formula hh (hz j) v hv)
  refine ((L.series v j).const_add _).congr' ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  rw [show ⟪(L.T.cuts j).P (L.profile.expansion.total m π₁),L.profile.expansion.velocity m v π₂⟫ =
    _ from L.finite _ _ _]
  congr 1
  simp only [L.leading j _ _ hv,hn]
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter,Finset.mem_range]
  omega

end Law

end QINilpotent.PaperI.Examples.Pulse
