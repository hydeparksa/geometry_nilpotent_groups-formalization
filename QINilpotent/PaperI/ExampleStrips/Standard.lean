module

public import QINilpotent.PaperI.ExampleStrips.Jacobian

/-! On the ordinary cuts distinct widths give no cross terms, and only the component perpendicular to X-invariants contributes. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Strips
open Module Set Filter Topology
open Heis Contact Paths MeasureTheory Cuts Mark Real
open Threshold.Strips (Law)
open scoped RealInnerProductSpace ENNReal NNReal

namespace Pattern
variable (P : Pattern)

noncomputable def cut (j : ℕ) :=
  (P.L.standard j).P.comp (P.L.flag.M 1).P

noncomputable def term (j k : ℕ) := R k * P.t k ^ 3 * ⟪P.cut j (P.F k),P.J k⟫

theorem diff (k : ℕ) (v : V) (l : Dual ℝ Plane) :
    P.L.S.HasD e v (P.profile.displacement k l) (P.profile.velocity k v l) :=
  P.profile.hasD k v l

theorem single (j k : ℕ) :
    ⟪(P.L.standard j).P (P.profile.displacement k π₁),P.profile.velocity k X π₂⟫ =
      P.term j k := by
  let M := P.L.standard j
  have hd := P.diff k X π₁
  have he := P.diff k X π₂
  have hy := P.diff k Y π₂
  have h := (hd.proj M).skew he
  rw [M.symm,real_inner_comm] at h
  unfold M at h
  rw [P.L.pair_eq _ _ hd] at h
  have a := congrArg (inner ℝ (P.cut j (P.profile.displacement k π₂))) (P.divergence k)
  simp only [inner_add_right,real_inner_smul_right,inner_zero_right] at a
  change ⟪P.cut j (P.profile.displacement k π₂),P.profile.velocity k X π₁⟫ = -_ at h
  have b : ⟪P.cut j (P.profile.displacement k π₂),P.profile.velocity k Y π₂⟫ = 0 :=
    P.L.diag_zero j hy
  rw [h,b,P.second,map_smul,map_smul,real_inner_smul_left,real_inner_smul_left] at a
  rw [term]
  linarith

theorem standard_X (j : ℕ) {z : Values Plane (Hilbert P.L.μ)}
    (h : Plain e (P.L.standard j) (P.change.original O) z) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, P.term j i) atTop (𝓝 (P.q z X)) := by
  refine (P.finite (M := P.L.standard j) ⟨j,le_rfl⟩ h X rfl).congr' (Eventually.of_forall fun n => ?_)
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single_of_mem i hi _ ,P.single]
  intro k _ hki
  exact P.L.cross_zero ge irr j i k hki _ _ _ (P.periodic i _) (P.periodic k _)
    (P.diff k X π₂)

theorem standard_Y (j : ℕ) {z : Values Plane (Hilbert P.L.μ)}
    (h : Plain e (P.L.standard j) (P.change.original O) z) : P.q z Y = 0 :=
  P.on_Y (M := P.L.standard j) ⟨j,le_rfl⟩ h (P.L.reflect_zero _)

end Pattern

end QINilpotent.PaperI.Examples.Strips
