module

public import QINilpotent.PaperI.FieldCost.Split

/-! The mixed and alternating estimates with different exponents on the two quotients. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U : Type*} [AddCommGroup U] [Module ℝ U] {x y : ℝ → Ω → U} {a b h : ℝ}
    {M N : Submodule ℝ U} {σ : ℝ → Ω → Ω}
variable [FiniteDimensional ℝ U] (B : U →ₗ[ℝ] Dual ℝ U) (P : Module.End ℝ U)
    (pm : ∀ u, P u ∈ M) (pr : ∀ u ∈ M, P u = u)
    (kill : ∀ u ∈ M, ∀ v ∈ N, B u v = 0)

include kill

theorem mixed_estimate {c d : ℝ} (hx : RowCost μ a x) (hy : RowCost μ b y)
    (hx' : ModCost μ c M x) (hy' : ModCost μ d N y) (ha : a+d ≤ h) (hb : c+b ≤ h) :
    FieldCost μ h (fun r ω => B (x r ω) (y r ω)) := by
  obtain ⟨P,pm,pr⟩ := choose_projection M
  have hh := (projected_pair B P pm kill hx hy').raise ha
  have hk := (RowCost.pair B (hx'.remainder P pr) hy).raise hb
  refine (hk.add hh).congr fun r => Eventually.of_forall fun ω => ?_
  simp only [map_sub,LinearMap.sub_apply,sub_add_cancel]

theorem area_estimate (le : M ≤ N) (skew : ∀ u v, B u v = -B v u)
    (hx : RowCost μ 1 x) (hy : RowCost μ 1 y)
    (hx' : ModCost μ b M x) (hy' : ModCost μ b M y)
    (hx'' : ModCost μ a N x) (hy'' : ModCost μ a N y)
    (ha : 1+a ≤ h) (hb : b+b ≤ h) :
    FieldCost μ h (fun r ω => B (x r ω) (y r ω)) := by
  obtain ⟨P,pm,pr⟩ := choose_projection M
  have h₁ := (projected_pair B P pm kill hx hy'').raise ha
  have h₂ := (projected_pair B P pm kill hy hx'').raise ha
  have h₃ := (RowCost.pair B (hx'.remainder P pr) (hy'.remainder P pr)).raise hb
  refine ((h₃.add h₁).sub h₂).congr fun r => Eventually.of_forall fun ω => ?_
  have he : B (P (x r ω)) (P (y r ω)) = 0 := kill _ (pm _) _ (le (pm _))
  simp only [map_sub,LinearMap.sub_apply,he,skew (x r ω) (P (y r ω))]
  abel

end QINilpotent.PaperI.Scaling
