module

public import QINilpotent.PaperI.ExampleStrips.Leading

/-! The varying transverse field, its derivative and the Jacobian are smooth compact packets. Their first differences are uniform in the strip type. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Strips
open Module Set Filter Topology
open Heis Contact Paths MeasureTheory Cuts Mark Real
open Threshold.Strips (Law)
open scoped RealInnerProductSpace ENNReal NNReal

noncomputable def transverse (t : ℝ) (p : Plane) := (Waves.strip.field t p).2

noncomputable def slope (t : ℝ) (p : Plane) := fderiv ℝ (transverse t) p X.1

theorem transverse_packet : Packet Waves.strip.δ transverse :=
  ⟨Waves.strip.pos,fun t ht p => (Waves.strip.packet.smooth t ht p).snd,
    fun _ ht => (Waves.strip.packet.slice ht).snd.period,
    fun _ ht => (Waves.strip.packet.slice ht).snd.flat⟩

theorem slope_packet : Packet Waves.strip.δ slope :=
  ⟨Waves.strip.pos,fun t ht p =>
      (transverse_packet.diff.smooth t ht p).clm_apply contDiffAt_const,
    fun _ ht => (Pattern.direction _ (transverse_packet.slice ht)).period,
    fun _ ht => (Pattern.direction _ (transverse_packet.slice ht)).flat⟩

theorem jac_packet : Packet Waves.strip.δ Waves.jac := by
  refine ⟨Waves.strip.pos,?_,fun _ ht => (Waves.strip.packet.slice ht).det.period,
    fun _ ht => (Waves.strip.packet.slice ht).det.flat⟩
  intro t ht p
  have h := Waves.strip.packet.diff.smooth t ht p
  have a := h.clm_apply (contDiffAt_const (c := Waves.i))
  have b := h.clm_apply (contDiffAt_const (c := Waves.j))
  exact (a.fst.mul b.snd).sub (a.snd.mul b.fst)

structure Bounds (C : ℝ) : Prop where
  ge : 1 ≤ C
  bound : ∀ t, |t| ≤ Waves.strip.time → ∀ p,
    |transverse 0 p| ≤ C ∧ |Waves.jac t p| ≤ C ∧
    |transverse t p - transverse 0 p| ≤ C * |t| ∧
    |Waves.jac t p - Waves.jac 0 p| ≤ C * |t| ∧
    |slope t p - slope 0 p| ≤ C * |t|

theorem bounds : ∃ C, Bounds C := by
  obtain ⟨a,ha,a'⟩ := transverse_packet.bounded
  obtain ⟨b,hb,b'⟩ := jac_packet.bounded
  obtain ⟨c,hc,c'⟩ := transverse_packet.taylor
  obtain ⟨d,hd,d'⟩ := jac_packet.taylor
  obtain ⟨e,he,e'⟩ := slope_packet.taylor
  refine ⟨a+b+c+d+e,by linarith,?_⟩
  intro t ht p
  have hs := ht.trans (Waves.strip.time_le.trans Waves.strip.ε_le)
  simp only [Real.norm_eq_abs] at a' b' c' d' e'
  exact ⟨(a' 0 (by rw [abs_zero]; exact half_pos Waves.strip.pos |>.le) p).trans (by linarith),
    (b' t hs p).trans (by linarith),
    (c' t hs p).trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)),
    (d' t hs p).trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)),
    (e' t hs p).trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))⟩

end QINilpotent.PaperI.Examples.Strips
