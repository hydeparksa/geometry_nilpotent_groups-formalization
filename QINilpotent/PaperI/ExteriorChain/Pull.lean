module

public import QINilpotent.PaperI.ExteriorChain.Relation
public import QINilpotent.PaperI.ExteriorWeak.Pull
public import QINilpotent.PaperI.AreaHigh.Algebra
public import QINilpotent.PaperI.AreaWindow.Derivative

/-! Linearity of pullback, the chain rule, and the disappearance of constant terms. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Exterior
open Cuts Mark Scaling Areas Transfer
variable {Ω G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [TopologicalSpace G] {V W Z : G → Hilbert μ}
    {H M : Type*} [Group H] [MetricSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d' : ExpChart H M}
    {P Q : M} [MeasurableSpace H] [BorelSpace H] (ν : Measure H)
    [IsHaarMeasure ν] [SFinite ν] [IsMulRightInvariant ν]
    (hd : smoothLaw d') (r : ℕ → H → G) (hr : ∀ n, Continuous (r n))

namespace pulled
omit [FiniteDimensional ℝ M] [SFinite ν] [IsMulRightInvariant ν] [IsTopologicalGroup H]

theorem add (h : Continuous V) (w : Continuous W) :
    pulled (d' := d') ν r hr (h.add w) = pulled ν r hr h + pulled ν r hr w :=
  paired_add (fun n => h.comp (hr n)) (fun n => w.comp (hr n))

theorem sub (h : Continuous V) (w : Continuous W) :
    pulled (d' := d') ν r hr (h.sub w) = pulled ν r hr h - pulled ν r hr w :=
  paired_sub (fun n => h.comp (hr n)) (fun n => w.comp (hr n))

theorem scale (h : Continuous V) (c : ℝ) :
    pulled (d' := d') ν r hr (h.const_smul c) = c • pulled ν r hr h :=
  paired_smul (fun n => h.comp (hr n)) (fun _ => c)

theorem sum {ι : Type*} {V : ι → G → Hilbert μ}
    (s : Finset ι) (h : ∀ j, Continuous (V j)) :
    pulled (d' := d') ν r hr (continuous_finsetSum s fun j _ => h j) =
      ∑ j ∈ s, pulled ν r hr (h j) :=
  paired_sum s fun j n => (h j).comp (hr n)

theorem eq {h : Continuous V} {w : Continuous W} (he : V = W) :
    pulled (d' := d') ν r hr h = pulled ν r hr w := by subst W; rfl

theorem zero {h : Continuous V} (he : V = 0) : pulled (d' := d') ν r hr h = 0 := by
  subst V
  exact paired_zero

end pulled

variable {L : Type*} [Group G] [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {a : ℝ} {Y : L}
omit [FiniteDimensional ℝ M] in
theorem pulled.derivative (h : Continuous V) (w : Continuous W)
    (line : ∀ g, HasDerivAt (fun t : ℝ => V (g * e.exp (t • Y))) (W g) 0)
    (y : ∀ n g t, r n (g * d'.exp (t • Q)) = r n g * e.exp (((2^n:ℝ)^a*t) • Y)) :
    pulled ν r hr w = atHeight a (D hd Q (pulled ν r hr h)) := by
  let c (n : ℕ) := (2^n:ℝ)^a
  have hh (n : ℕ) (g : H) :
      HasDerivAt (fun t : ℝ => (V ∘ r n) (g * d'.exp (t • Q))) (c n • W (r n g)) 0 := by
    have d := (line (r n g)).scomp_of_eq (0:ℝ) ((hasDerivAt_id' (0:ℝ)).const_mul (c n))
      (mul_zero _).symm
    simpa only [c,Function.comp_def,y,mul_one] using d
  unfold pulled
  erw [paired_derivative hd _ (fun n => (w.comp (hr n)).const_smul (c n)) hh,
    paired_smul (fun n => w.comp (hr n)) c]
  funext n
  exact (inv_smul_smul₀ (by unfold c; positivity : c n ≠ 0) _).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {i : E →ₗ[ℝ] M} {δ : Dilations H} {c : ℕ}
    [MeasurableSpace M] [BorelSpace M]
    (T : Stratified d' δ i c) (hν : IsAddHaarMeasure (ν.map d'.exp.symm))
omit [Group G] in
include T hν in
theorem pulled.constant (w : Hilbert μ) (s : ℝ) :
    High (Square μ) (ν.map d'.exp.symm)
      (atHeight s (pulled (d' := d') ν r hr (continuous_const (y := w)))) := by
  apply High.of_horizontal T (squareCosts μ)
  intro x
  rw [← atHeight_D]
  unfold pulled
  rw [paired_derivative _ _ (U := fun _ _ => 0) (fun _ => continuous_const)
    (fun _ _ => hasDerivAt_const _ _),paired_zero]
  rw [show atHeight s (0 : Family d' μ) = 0 from map_zero (heightMap _ _ _)]
  exact .zero (squareCosts μ) _

end Exterior

end QINilpotent.PaperI
