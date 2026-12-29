module

public import QINilpotent.PaperI.UpperArea.Theorem

/-! Lengths of the four kinds of directions. The real parameter for the minimum is independent of the rational parameter used for the actual list. -/
@[expose] public section
namespace QINilpotent.PaperI.Upper
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Ordered
open scoped RealInnerProductSpace

variable {ι κ Λ : Type}
variable {γ δ t : ℝ}

noncomputable def topLen (δ t : ℝ) : ℝ := 1 + t/2 + δ
noncomputable def botLen (δ t : ℝ) : ℝ := 1 + t/2 - δ/2

noncomputable def scale (δ t : ℝ) : Axis ι κ Λ → ℝ
  | .space _ => 1
  | .clock => 2
  | .upper _ => topLen δ t
  | .lower _ => botLen δ t

structure Margin (γ δ : ℝ) : Prop where
  nonneg : 0 ≤ γ
  pos : 0 < δ
  small : δ < 1 / 40
  room : (1 + δ) * γ < 1 - 2*δ

theorem margin_exists (h : γ ∈ Ico (0:ℝ) 1) :
    ∃ d : ℚ, Margin γ d := by
  obtain ⟨d,h₀,h₁⟩ := exists_rat_btwn (show (0:ℝ) < min (1/40) ((1-γ)/4) from
    lt_min (by norm_num) (by linarith [h.2]))
  obtain ⟨hd,hg⟩ := lt_min_iff.mp h₁
  exact ⟨d,h.1,h₀,hd,by nlinarith [h.2]⟩

structure Range (δ t : ℝ) : Prop where
  base : 0 ≤ t
  cap : t ≤ 2-3*δ

namespace Margin
variable (h : Margin γ δ) (k : Range δ t)
include h k

theorem bounds : 0 < botLen δ t ∧ botLen δ t < topLen δ t ∧ topLen δ t < 2 := by
  unfold topLen botLen
  have hp := h.pos
  have hs := h.small
  have hb := k.base
  have hc := k.cap
  constructor
  · linarith
  constructor <;> linarith

theorem limits (j : Axis ι κ Λ) : scale δ t j ∈ Ioc (0:ℝ) 2 := by
  obtain ⟨a,b,c⟩ := h.bounds k
  cases j <;> simp only [scale,mem_Ioc] <;> constructor <;> linarith

theorem mixed : topLen δ t * (1 + γ) < 2+t := by
  have x := mul_le_mul_of_nonneg_left (show γ ≤ 1 by nlinarith [h.pos,h.nonneg,h.room]) k.base
  unfold topLen
  nlinarith [h.room,h.pos]

end Margin

end QINilpotent.PaperI.Upper
