module

public import QINilpotent.PaperI.ScaleUniform.Compact

/-! Along any converging sequence of positive scale ratios the limiting homomorphism is unchanged. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Filter Topology MeasureTheory
open scoped ENNReal Pointwise

variable {Ω G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] {d : ExpChart H M}

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [TopologicalSpace G] [IsTopologicalGroup G] {e : ExpChart G L}
    {m : ℕ} {D : CentralFiltration d m}
    [FiniteDimensional ℝ M] [IsProbabilityMeasure μ]

namespace Cocycle
variable (F : Cocycle μ G d) {c : ℕ} {C : CentralFiltration e c}
    (P : Split C) (Q : Split D)
variable [FiniteDimensional ℝ L]
variable {F P Q} {Φ : L → M} (s : F.Limit P Q Φ)
namespace Limit


omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ M] [IsProbabilityMeasure μ] in
theorem scaled_change (F : Cocycle μ G d) (P : Split C) (Q : Split D) (r t : ℝ) (x : L) (ω : Ω) :
    F.scaled P Q (r*t) x ω = Q.dil r (F.scaled P Q t (P.dil r⁻¹ x) ω) := by
  simp only [scaled,arg,Q.dil_dil,P.dil_dil,mul_inv_rev]

include s in
theorem ratio {I : Type*} {l : Filter I} {n : I → ℕ} (hn : Tendsto n l atTop)
    {r : I → ℝ} {a : ℝ} (hr : Tendsto r l (𝓝 a)) (ha : a ≠ 0)
    {y : I → L} {x : L} (hy : Tendsto y l (𝓝 x)) :
    MomentLimit μ l (fun i => F.scaled P Q (r i * dy (n i)) (y i)) (Φ x) := by
  have v : PolynomialMap (fun p : ℝ × L => P.dil p.1 p.2) :=
    P.poly_dil (.linear (LinearMap.fst ℝ ℝ L)) (.linear (LinearMap.snd ℝ ℝ L))
  have w : PolynomialMap (fun p : ℝ × M => Q.dil p.1 p.2) :=
    Q.poly_dil (.linear (LinearMap.fst ℝ ℝ M)) (.linear (LinearMap.snd ℝ ℝ M))
  have u : Tendsto (fun i => P.dil (r i)⁻¹ (y i)) l (𝓝 (P.dil a⁻¹ x)) :=
    by
      have hh := (v.continuous.tendsto (a⁻¹,x)).comp ((hr.inv₀ ha).prodMk_nhds hy)
      exact hh
  have k := ((MomentLimit.deterministic hr).pair (s.along hn u)).poly w
  change MomentLimit μ _ _ (Q.dil a (Φ (P.dil a⁻¹ x))) at k
  rw [← s.homogeneous,P.cancel ha] at k
  exact k.congr (Eventually.of_forall fun i => Eventually.of_forall fun ω =>
    (scaled_change F P Q (r i) (dy (n i)) (y i) ω).symm)

end Limit
end Cocycle

end QINilpotent.PaperI.Scaling
