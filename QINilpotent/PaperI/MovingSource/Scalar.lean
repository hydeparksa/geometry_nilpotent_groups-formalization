module

public import QINilpotent.PaperI.MovingSource.Limit
public import QINilpotent.PaperI.MovingFibre.Increment

/-! The scalar readings on the free group are uniformly Lipschitz and retain the fixed flag estimates everywhere. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric Measure
open scoped NNReal

open Hull
universe u
variable {G : Type*} {L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {c : ℕ} {C : CentralFiltration e c} (P : Split C)

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} {D : CentralFiltration d m} (Q : Split D)

variable {P Q} (Φ : Identification P Q)
    {n : ℕ} (W : Free.Model (letters Q) n) (hc : c ≤ n)

variable {B : Set G} {E : Set H} (T : Family e d B E)
    {Ω : Type u} [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω]
    [SecondCountableTopology Ω] (π : Ω ≃ₜ T.carrier)

theorem scalar_rebased (p : Dual ℝ (letters Q)) (F : G → H) (x y : W.G) :
    scalar Φ W hc p (rebased F (sourceMap Φ W hc x)) y =
      scalar Φ W hc p F (x*y) - scalar Φ W hc p F x := by
  simp only [scalar,rebased,projection_sub,map_sub p,map_mul]

theorem slow_of_fixed {ι : Type*} (b : Basis ι ℝ (letters Q)) (j : ι)
    {p : Dual ℝ (letters Q)} {ν : ℝ} {F : ℕ → G → H}
    (h : Fixed Φ F p (b j) ν) :
    ∃ B, 0 ≤ B ∧ ∀ k, ∃ a, Slow W b j (scalar Φ W hc p (F k)) a ν B := by
  obtain ⟨a,B,hB,_,u⟩ := h
  refine ⟨B,hB,fun k => ⟨a k,fun x t => ?_⟩⟩
  rw [← scalar_rebased,scalar,sourceMap,W.hom_lift,map_smul (letter Φ)]
  exact u k _ t

omit [CompactSpace Ω] [T2Space Ω] [SecondCountableTopology Ω] in
theorem scalar_cont (p : Dual ℝ (letters Q)) :
    Continuous (fun z : Ω × W.G => scalar Φ W hc p (π z.1).val z.2) :=
  (p.comp (projection Q)).continuous_of_finiteDimensional.comp
    ((T.log_cont π).comp (((source_cont Φ W hc).comp continuous_snd).prodMk continuous_fst))

variable [MeasurableSpace Ω] [BorelSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (inv : (T.motion π).Invariant μ)

include inv in
omit [T2Space Ω] in
theorem scalar_lip (p : Dual ℝ (letters Q)) :
    ∃ K : ℝ≥0, ∀ ω, LipschitzWith K (scalar Φ W hc p (π ω).val) := by
  have kill (x y : M) : (p.comp (projection Q)) (d.ad x y) = 0 := by
    have h : Q.project 0 (d.ad x y) = 0 := Q.ordinary.kill x y
    simp only [projection,LinearMap.comp_apply,h,map_zero]
  exact (T.regular π inv D _ kill).shifted_lip (source_cont Φ W hc) W.H

end QINilpotent.PaperI.Moving
