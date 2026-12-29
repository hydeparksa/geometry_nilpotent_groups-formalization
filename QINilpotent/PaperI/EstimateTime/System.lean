module

public import QINilpotent.PaperI.EstimateTime.Rockland
public import QINilpotent.PaperI.EstimateRaw.Operator

/-! High tests of the rows imply high tests of the positive Rockland
operator. The generators acting on the rows may depend on the sample. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped SchwartzMap

open Scaling Operator Heat
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [MeasurableSpace L] {ν : Measure L} {W U : Raw L Ω}
    [FiniteDimensional ℝ L] [IsTopologicalGroup G] {c : ℕ}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} [BorelSpace L] [IsAddHaarMeasure ν]
    (H : Stratified e δ i c)
    {ι κ : Type*} {Y : Ω → ι → L}
    [IsProbabilityMeasure μ] {a : ι → ℕ}

namespace Operator.System
variable [Fintype κ] (S : System a κ)

theorem left_factor (j : κ) : ∃ T, adj (S.piece j) = adj (S.row j) * T := by
  let k := S.exponent j - 1
  have eq : S.exponent j = k + 1 := (Nat.sub_add_cancel (S.exponent_pos j)).symm
  refine ⟨S.row j * (adj (S.row j) * S.row j)^k,?_⟩
  rw [piece,square_self,eq,pow_succ',mul_assoc]

theorem high (hy : ∀ j, PolyMoments μ (fun ω => Y ω j))
    (h : ∀ j, RawHigh e μ (Square μ) ν (applied H.central Y (adj (S.row j)) W)) :
    RawHigh e μ (Square μ) ν (applied H.central Y S.combined W) := by
  change RawHigh _ _ _ _ (action H.central Y W (∑ j, adj (S.piece j) * S.piece j))
  rw [_root_.map_sum]
  apply RawHigh.sum
  intro j _
  change RawHigh _ _ _ _ (applied H.central Y (adj (S.piece j) * S.piece j) W)
  obtain ⟨T,eq⟩ := S.left_factor j
  rw [eq,mul_assoc,applied_mul]
  exact (h j).operator H hy _

end Operator.System

namespace Heat.Letters
variable (T : Letters ι) [Fintype (Option T.Other)] (p : T.Other → ℕ) (hp : ∀ j, 0 < p j)

theorem high (hy : ∀ j, PolyMoments μ (fun ω => Y ω j))
    (time : RawHigh e μ (Square μ) ν (applied H.central Y (adj T.heat) W))
    (powers : ∀ j : T.Other, RawHigh e μ (Square μ) ν
      (applied H.central Y (adj ((FreeAlgebra.ι ℝ j.val)^p j)) W)) :
    RawHigh e μ (Square μ) ν (applied H.central Y (T.system p hp).combined W) := by
  apply (T.system p hp).high H hy
  intro j
  cases j with
  | none => exact time
  | some j => exact powers j

end Heat.Letters

end QINilpotent.PaperI.Estimates
