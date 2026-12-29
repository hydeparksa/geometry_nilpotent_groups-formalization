module

public import QINilpotent.PaperI.ExampleLaw.Dominated
public import QINilpotent.PaperI.ExampleJets.Complete
public import QINilpotent.PaperI.ExampleHeis.Ordinary
public import QINilpotent.PaperI.StationaryVelocity.Data

/-! The sampling space need not itself be compact. We require measurability on each evaluation and uniform bounds in left frames. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Heis
open Module Set Filter Topology
open Paths Scaling Cuts Mark MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal NNReal

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]


noncomputable instance H.meas : MeasurableSpace H := borel H
instance H.borel : BorelSpace H := ⟨rfl⟩
instance H.second : SecondCountableTopology H := H.chart.secondCountableTopology
instance H.compact : LocallyCompactSpace H := H.chart.isClosedEmbedding.locallyCompactSpace

structure System (μ : Measure Ω) [IsProbabilityMeasure μ] where
  S : Action H (Hilbert μ)
  shift : H → Ω → Ω
  mp : ∀ g, MeasurePreserving (shift g) μ μ
  one : ∀ ω, shift 1 ω = ω
  mul : ∀ g h ω, shift (g*h) ω = shift h (shift g ω)
  acts : ∀ g u, ⇑(S.T g u) =ᵐ[μ] u ∘ shift g
  strong : S.Strong
  stationary : Stationary S

structure Family (T : System μ) where
  u : Ω → H → H
  B : Ω → H → FrameMap
  based : ∀ ω, u ω 1 = 1
  measurable : ∀ g, Measurable (fun ω => u ω g)
  rule : ∀ g h ω, u ω (g*h) = u ω g * u (T.shift g ω) h
  frame : ∀ ω, Frame (u ω) (B ω)
  contact : ∀ ω g v, v.2 = 0 → (B ω g v).2 = 0
  jets : ∀ n : ℕ, ∃ b : ℝ, 1 ≤ b ∧ ∀ ω, Jets n b (B ω)
  K : ℝ
  unit : 1 ≤ K
  bi : ∀ ω, Bi e (u ω) K

theorem log_bound {g : H} {r : ℝ} (hr : 0 ≤ r) (h : length e g ≤ r) :
    ‖e.exp.symm g‖ ≤ 2*r+5*r^2 := by
  rcases hr.eq_or_lt with hr|hr
  · subst r
    rw [eq_one e smooth (h.antisymm (nonneg e _)),e.exp.symm_apply_eq.mpr e.zero.symm]
    simp
  obtain ⟨s,w,hs⟩ : ∃ s, Geometry.Polygon e LinearMap.id g s ∧ s < 2*r := by
    obtain ⟨s,w,hs⟩ := exists_lt_of_csInf_lt ⟨_,reach e g⟩ (show length e g < 2*r by linarith)
    exact ⟨s,w,hs⟩
  have hx := (horizontal g).1.trans h
  have hy := (horizontal g).2.trans h
  change ‖((g.x,g.y),g.z+g.x*g.y/2)‖ ≤ _
  simp only [Prod.norm_def,Real.norm_eq_abs,max_le_iff]
  refine ⟨⟨by nlinarith,by nlinarith⟩,(abs_add_le _ _).trans ?_⟩
  rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  nlinarith [mul_le_mul hx hy (abs_nonneg _) hr.le,(coord_polygon w).2.2,w.nonneg]


end QINilpotent.PaperI.Examples.Heis
