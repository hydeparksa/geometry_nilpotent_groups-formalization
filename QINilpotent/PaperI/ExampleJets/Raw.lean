module

public import QINilpotent.PaperI.ExampleJets.Maps

/-! The ordinary derivative of a map in left frames, before and after passage to the limit. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Heis
open Module Set Filter Topology
open scoped ContDiff
open Paths
open scoped NNReal

variable {u : H → H} {B : H → FrameMap}

noncomputable def toRaw (y : ℝ) (A : FrameMap) (z : ℝ) :=
  ((transport y).comp A).comp (transport (-z))

theorem toRaw_continuous : Continuous (fun w : ℝ × FrameMap × ℝ => toRaw w.1 w.2.1 w.2.2) :=
  ((smooth_transport.continuous.comp continuous_fst).clm_comp continuous_snd.fst).clm_comp
    (smooth_transport.continuous.comp continuous_snd.snd.neg)

noncomputable def derivative (u : H → H) (B : H → FrameMap) (x : V) :=
  toRaw (u (H.coord.symm x)).y (B (H.coord.symm x)) x.1.2

theorem Frame.raw (h : Frame u B) (x : V) :
    HasFDerivAt (fun y => H.coord (u (H.coord.symm y))) (derivative u B x) x := by
  have hh : Field (H.coord ∘ u) := h.smooth
  have eq (g : H) : D (H.coord ∘ u) g = (transport (u g).y).comp (B g) := by
    apply ContinuousLinearMap.ext
    intro v
    apply (hh.deriv g v).unique
    simpa only [zero_smul,e.zero,mul_one,Function.comp_def] using!
      speed_coord.mp (h.speed (Speed.line e g v 0))
  have hd := hh.ordinary x
  rw [ordinary,eq] at hd
  exact hd

theorem of_raw (hu : Continuous u) (hb : Field B)
    (hd : ∀ x, HasFDerivAt (fun y => H.coord (u (H.coord.symm y))) (derivative u B x) x) :
    Frame u B := by
  refine ⟨?_,hb,?_⟩
  · apply contDiff_infty.mpr
    intro n
    induction n with
    | zero =>
      rw [Nat.cast_zero,contDiff_zero]
      exact H.chart.continuous.comp (hu.comp H.chart.symm.continuous)
    | succ n ih =>
      rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
      refine ⟨fun x => (hd x).differentiableAt,by simp,?_⟩
      rw [show fderiv ℝ _ = derivative u B from funext fun x => (hd x).fderiv]
      have ht := contDiff_infty.mp smooth_transport n
      exact ((ht.comp ih.fst.snd).clm_comp (contDiff_infty.mp hb n)).clm_comp
        (ht.comp contDiff_fst.snd.neg)
  intro γ t v h
  have c := (hd _).comp_hasDerivAt t (speed_coord.mp h)
  apply speed_coord.mpr
  simpa only [derivative,toRaw,ContinuousLinearMap.comp_apply,Function.comp_def,
    H.coord,Equiv.coe_fn_mk,Equiv.coe_fn_symm_mk,transport_inv] using! c

namespace Iteration
variable {Ω : Type} (P : Iteration Ω)


theorem raw_continuous (o : Ω) : Continuous (derivative (P.map o) (P.limit o)) := by
  have hc := H.continuous_y.comp ((P.cont o).comp H.chart.symm.continuous)
  have hd := (P.smooth_limit o).continuous.comp H.chart.symm.continuous
  exact toRaw_continuous.comp (hc.prodMk (hd.prodMk continuous_fst.snd))

theorem raw_tendsto (o : Ω) (x : V) :
    Tendsto (fun w : ℕ × V => derivative (P.u o w.1) (P.B o w.1) w.2)
      (atTop ×ˢ 𝓝 x) (𝓝 (derivative (P.map o) (P.limit o) x)) := by
  have hs : Tendsto (fun w : ℕ × V => H.coord.symm w.2) (atTop ×ˢ 𝓝 x) (𝓝 (H.coord.symm x)) :=
    (H.chart.symm.continuous.tendsto _).comp tendsto_snd
  have hi : Tendsto (@Prod.fst ℕ V) (atTop ×ˢ 𝓝 x) atTop := tendsto_fst
  have hh := P.joint o hi hs
  have hu : Tendsto (fun w : ℕ × V => (P.u o w.1 (H.coord.symm w.2)).y) (atTop ×ˢ 𝓝 x)
      (𝓝 (P.map o (H.coord.symm x)).y) := (H.continuous_y.tendsto _).comp hh
  have hb := (P.regular o).joint (P.tends o) hi hs
  have hz : Tendsto (fun w : ℕ × V => w.2.1.2) (atTop ×ˢ 𝓝 x) (𝓝 x.1.2) :=
    (continuous_fst.snd.tendsto x).comp tendsto_snd
  have ht := hu.prodMk_nhds (hb.prodMk_nhds hz)
  have hh' := (toRaw_continuous.tendsto _).comp ht
  exact hh'

theorem limiting (o : Ω) : Frame (P.map o) (P.limit o) := by
  refine of_raw (P.cont o) (P.smooth_limit o) ?_
  refine derivative_limit (p := fun i y => H.coord (P.u o i (H.coord.symm y)))
    (q := fun y => H.coord (P.map o (H.coord.symm y)))
    (b := derivative (P.map o) (P.limit o))
    (a := fun i => derivative (P.u o i) (P.B o i))
    (fun i => (P.frame o i).raw)
    (fun x => (H.chart.continuous.tendsto _).comp (P.point o (H.coord.symm x))) ?_ ?_
  · exact P.raw_continuous o
  exact P.raw_tendsto o

end Iteration


end QINilpotent.PaperI.Examples.Heis
