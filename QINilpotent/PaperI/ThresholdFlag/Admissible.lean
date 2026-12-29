module

public import QINilpotent.PaperI.ThresholdFlag.Strong

/-! A common family of auxiliary cuts supplies primitives on each band. The one-direction inverse estimate makes the projected primitives Cauchy. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric


namespace Threshold
open Cuts Mark
open scoped RealInnerProductSpace
universe u

variable {G : Type*} [Group G] [TopologicalSpace G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Action G E} [CompleteSpace E] {Y : L} {v u : E} (hS : S.Strong)
namespace Frequency
variable {x y : E} {r t : ℝ} {M : Space S}
open Real
variable {hS} (B : Band hS e M Y r) {z : ℝ}

theorem closed_derivative (hS : S.Strong) {p q : ℕ → E}
    (d : ∀ n, S.HasD e Y (p n) (q n))
    (hp : Tendsto p atTop (𝓝 x)) (hq : Tendsto q atTop (𝓝 y)) :
    S.HasD e Y x y := by
  have eq (t : ℝ) : S.T (e.exp (t • Y)) x = inc e S Y y t + x := by
    have hh := ((orbit hS e Y t).continuous.continuousAt.tendsto.comp hq).add hp
    apply tendsto_nhds_unique ((S.T _).continuous.continuousAt.tendsto.comp hp)
    refine hh.congr' (Eventually.of_forall fun n => ?_)
    change inc e S Y (q n) t + p n = _
    rw [inc_primitive hS (d n),sub_add_cancel]
    rfl
  unfold Action.HasD
  simp_rw [eq]
  have k := inc_deriv (e := e) hS Y y 0
  rw [zero_smul,e.zero,S.one] at k
  exact k.add_const _

theorem Band.cauchy (hr : 0 < r) {p q : ℕ → E}
    (hp : ∀ n, p n ∈ B.piece.W) (d : ∀ n, S.HasD e Y (p n) (q n))
    (hq : CauchySeq q) : CauchySeq p := by
  have hk := mul_pos factor_pos hr
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hq _ (div_pos hε hk)
  refine ⟨N,fun m hm n hn => ?_⟩
  have k := (lt_div_iff₀' hk).mp (hN m hm n hn)
  rw [dist_eq_norm] at k ⊢
  exact (B.inverse hr (B.piece.W.sub_mem (hp m) (hp n)) ((d m).sub (d n))).trans_lt k

variable [IsTopologicalGroup G]

theorem Band.admissible (hr : 0 < r) (ho : M.W ≤ (Space.fixed S ⊤).Wᗮ)
    {P : ℕ → Space S} (common : Common e P) : Admissible e B.piece := by
  have le := B.sub.trans ho
  refine ⟨le,fun α hα => ?_⟩
  have ha (n : ℕ) := (common.cut n).solve α hα
  choose p _ d using ha
  have conv (a : L) : Tendsto (fun n => B.piece.P ((P n).P (α a))) atTop
      (𝓝 (B.piece.P (α a))) := by
    have k := B.piece.P.continuous.continuousAt.tendsto.comp (common.strong (α a))
    have lhs := (Space.fixed S ⊤).W.le_orthogonal_orthogonal.trans (Submodule.orthogonal_le le)
    rw [map_sub,B.piece.kill (lhs ((Space.fixed S ⊤).mem _)),sub_zero] at k
    exact k
  obtain ⟨u,hu⟩ := cauchySeq_tendsto_of_complete (B.cauchy hr (fun n => B.piece.mem (p n))
    (fun n => (d n Y).proj _) (conv Y).cauchySeq)
  exact ⟨u,B.piece.closed.mem_of_tendsto hu (Eventually.of_forall fun n => B.piece.mem _),
    fun a => closed_derivative hS (fun n => (d n a).proj _) hu (conv a)⟩

end Frequency

end Threshold

end QINilpotent.PaperI
