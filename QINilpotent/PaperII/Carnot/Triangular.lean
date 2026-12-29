module

public import QINilpotent.PaperII.Carnot.Filtration
public import QINilpotent.Common.Lower

/-! The derivative of the adjoint action raises weight. Apply this
successively modulo the terms of the filtration to obtain the same
estimate for the difference between conjugation and the identity. -/
@[expose] public section
namespace QINilpotent.PaperII

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]

namespace Stratified
variable {G V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)

noncomputable def central : CentralFiltration e c where
  smooth := H.smooth
  stage := filtration e i
  start := H.start
  stop := H.last
  nested := filtration_antitone
  lower x _ _ hy := by simpa only [zero_add] using H.ad_filtration (H.base x) hy

include H in
theorem Ad_preserves (a : L) {q : ℕ} {y : L} (hy : y ∈ filtration e i q) (t : ℝ) :
    e.Ad (e.exp (t • a)) y ∈ filtration e i q := by
  induction q generalizing t with
  | zero => exact H.base _
  | succ q ih =>
    have diff := derivative_mem_submodule (ExpChart.Ad_deriv H.smooth a y)
      (fun s => H.ad_filtration (H.base a) (ih (filtration_antitone (Nat.le_succ _) hy) s)) t
    rw [zero_smul,e.zero,e.Ad_one,zero_add] at diff
    simpa only [sub_add_cancel] using Submodule.add_mem _ diff hy

include H in
theorem Ad_difference {p q : ℕ} {a y : L} (ha : a ∈ filtration e i p)
    (hy : y ∈ filtration e i q) :
    e.Ad (e.exp a) y - y ∈ filtration e i (p+q+1) := by
  have diff := derivative_mem_submodule (ExpChart.Ad_deriv H.smooth a y)
    (fun s => H.ad_filtration ha (H.Ad_preserves a hy s)) 1
  rwa [zero_smul,e.zero,e.Ad_one,one_smul] at diff

noncomputable def triangular : Triangular e where
  depth := c
  stage := filtration e i
  start := H.start
  stop := H.last
  ad x := (e.Ad (e.exp x)).toLinearMap
  conj x y := (e.exp_Ad (e.exp x) y).symm
  raise := by
    intro p q a y ha hy
    have h := H.Ad_difference ha hy
    exact ⟨filtration_antitone (Nat.succ_le_succ (Nat.le_add_right p q)) h,
      filtration_antitone (Nat.succ_le_succ (Nat.le_add_left q p)) h⟩

noncomputable def grading : Grading H.triangular D where
  linear r := (D.linear e r).toLinearMap
  action _ hr x := (D.linear_exp e hr x).symm
  nested _ := filtration_antitone (Nat.le_succ _)
  split p v hv := ⟨H.layer p v,fun _ hr => H.weight (H.layer_mem _ _) hr,H.tail_mem hv⟩

end Stratified
end QINilpotent.PaperII
