module

public import QINilpotent.PaperI.MarkAverage.Law

/-! Averaging through the ordinary second layer and cancelling the constant part of the original velocity. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {H N V Z : Type*} [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    {l : ExpChart N H} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ Z]
    {b d θ ψ : Values H (Hilbert μ)}
variable [IsProbabilityMeasure μ]
namespace Ordinary
variable (O : Ordinary l V Z)

theorem average (h : Gauged l b d θ ψ) :
    O.q (mean μ ψ) = O.q (mean μ θ) + O.q (mean μ d) -
      pair O.γ (push O.p b) (push O.p θ) -
      (1/2 : ℝ) • pair O.γ (push O.p b) (push O.p d) := by
  let _ := FiniteDimensional.completeSpace ℝ Z
  have ht := (rep_real θ).push O.q
  have hd := (rep_real d).push O.q
  have hs := ((rep_real b).push O.p).expectation ((rep_real θ).push O.p) O.γ
  have hr := ((rep_real b).push O.p).expectation ((rep_real d).push O.p) O.γ
  have he := (O.second h).integral
  have h₁ : Integrable (fun ω => O.q (rep θ ω) + O.q (rep d ω)) μ :=
    ht.integrable.add hd.integrable
  have h₂ : Integrable (fun ω => O.q (rep θ ω) + O.q (rep d ω) -
      O.γ (O.p (rep b ω)) (O.p (rep θ ω))) μ := h₁.sub hs.1
  have h₃ : Integrable (fun ω => (1/2:ℝ) • O.γ (O.p (rep b ω)) (O.p (rep d ω))) μ :=
    hr.1.smul (1/2:ℝ)
  rw [integral_sub h₂ h₃,integral_sub h₁ hs.1,
    integral_add ht.integrable hd.integrable,ht.integral,hd.integral,
    integral_smul,hs.2,hr.2,mean_push,mean_push,mean_push] at he
  exact he.symm

omit [FiniteDimensional ℝ Z] in
theorem mean_first (h : Gauged l b d θ ψ) (hd : mean μ d = 0) :
    O.p (mean μ ψ) = O.p (mean μ θ) := by
  rw [← mean_push,O.first h,map_add,mean_push,mean_push,hd,map_zero,add_zero]

theorem change (h : Gauged l b d θ ψ) (hd : mean μ d = 0)
    (hc : O.p (mean μ b) = 0) {y : Values V (Hilbert μ)} {a : V}
    (ht : push O.p θ = simple a (ones μ) + y) :
    O.q (mean μ ψ) - O.q (mean μ θ) =
      -pair O.γ (push O.p b) y - (1/2 : ℝ) • pair O.γ (push O.p b) (push O.p d) := by
  rw [O.average h,hd,map_zero,ht,map_add,pair_const O.γ (by rw [mean_push,hc])]
  abel

end Ordinary

end QINilpotent.PaperI.Mark
