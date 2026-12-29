module

public import QINilpotent.PaperI.ExampleBlock.Frame
public import QINilpotent.PaperI.ExamplePulse.Area

/-! Normalised packet values and velocity fields. The parameter t selects either the actual profile or its first variation. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Pulse
open Module Set Filter Topology
open Heis Contact Real Metric MeasureTheory Paths Heis.Turn
open Contact.Waves (A smoothA)
open scoped NNReal ENNReal


namespace Block
variable (B : Block)


noncomputable def value (t : ℝ) (s : Lattice.Space) : Plane :=
  B.r • linear (rev B.d) (D.field t (angle s))

theorem proj (s : Lattice.Space) :
    ((B.disp s).x,(B.disp s).y) = B.t • B.value B.t s := by
  rw [disp,lift,MonoidHom.comp_apply,Turn.horizontal]
  change linear _ (B.r • B.t • D.field _ _) = _
  rw [map_smul,map_smul,smul_comm]
  rfl

theorem velocity {t : ℝ} (ht : |t| < D.δ) {γ : ℝ → H} {a : ℝ} {v : V}
    (h : Speed e γ a v) (s : Lattice.Space) :
    HasDerivAt (fun x => B.value t (B.act s (γ x))) (B.matrix t (B.act s (γ a)) v).1 a := by
  let g (x : ℝ) := B.origin s * rot B.d (γ x)
  have hg : Speed e g a (mat B.d v) := translate_speed (Turn.speed B.d h) _
  have he := (linear (rev B.d)).hasFDerivAt.comp_hasDerivAt _ (scaled ht B.pos hg)
  simp only [Function.comp_def,map_smul] at he
  simp only [value,B.origin_mul,(evaluation (D.packet.slice ht)).2,B.matrix_apply,
    (evaluation ((D.response_packet _).slice ht)).2]
  exact he

theorem continuous_value {t : ℝ} (ht : |t| < D.δ) :
    Continuous (B.value t) :=
  (continuous_const (y := B.r)).smul ((linear (rev B.d)).continuous.comp (evaluation (D.packet.slice ht)).1)

theorem continuous_matrix {t : ℝ} (ht : |t| < D.δ) :
    Continuous (B.matrix t) := by
  have hc := (evaluation ((D.response_packet B.r⁻¹).slice ht)).1
  exact continuous_const.clm_comp (hc.clm_comp continuous_const)

theorem bound {t : ℝ} (ht : |t| ≤ D.time) (s : Lattice.Space) (v : V) :
    ‖(B.matrix t s v).1‖ ≤ D.B * ‖v‖ := by
  rw [B.matrix_apply,mat_apply,Turn.norm]
  have h := D.bound ht B.unit (angle s) (mat B.d v)
  rw [mat_norm] at h
  exact (norm_fst_le _).trans h

theorem area_mean {μ : Measure Lattice.Ω} [IsProbabilityMeasure μ] {i : ℕ}
    (h : Lattice.Uniform μ i) (v : V) (hv : v.2 = 0) :
    (∫ s, area (B.value 0 (s i)) (B.matrix 0 (s i) v).1 ∂μ) =
      B.r * (2 * coefficient * (mat B.d v).1.1) := by
  have he (s) : area (B.value 0 s) (B.matrix 0 s v).1 =
      B.r * wedge B.r⁻¹ (mat B.d v) (angle s) := by
    rw [value,B.matrix_apply,mat_apply]
    have hs (x y : Plane) : area (B.r • x) y = B.r * area x y := by simp [area]; ring
    rw [hs,Turn.det]
    rfl
  simp only [he]
  rw [integral_const_mul,wedge_mean h _ (mat B.d v) hv]

end Block

end QINilpotent.PaperI.Examples.Pulse
