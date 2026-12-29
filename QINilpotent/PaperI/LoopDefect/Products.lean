module

public import QINilpotent.PaperI.LoopDefect.Marks
public import QINilpotent.PaperI.LoopSecond.Derivative
public import QINilpotent.PaperI.ReturnDrift.Theorem

/-! Two-box products of an incoming value and a translated increment. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers

variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ} [Fintype ι]
variable {Ω G L : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {X Y : L} {S : Action G (Hilbert μ)}
    {R : Potential S T} {A B : Coefficients Ω U}
variable {σ : DyadicLaw G} {d u : ℝ} {C : Set (G × G)} {c : Coordinates T ι}
    {p : ι → ℝ} (m₀ : Measured σ R c p) (x : U)

noncomputable def lhs (σ : DyadicLaw G) (R : Potential S T) (n : ℕ) (z : G × G) :=
  R.f (σ.act n z.1)

noncomputable def rhs (σ : DyadicLaw G) (R : Potential S T) (n : ℕ) (z : G × G) (ω : Ω) :=
  R.f (σ.act n z.2) (R.P.shift (σ.act n z.1) ω)

theorem left_box {l : Dual ℝ U} (h : BoxCost d (sample σ (R.row l))) (hc : IsCompact C) :
    ScalarCost μ C d (fun n z ω => l (lhs σ R n z ω)) :=
  ⟨_,(h _ (hc.image continuous_fst)).comp (i := fun _ => Prod.fst)
    (fun _ _ hz => mem_image_of_mem _ hz),fun _ _ _ => R.row_ae _ _⟩

include m₀

theorem Measured.left (hc : IsCompact C) : Priced μ C c p (lhs σ R) :=
  fun i => left_box (m₀ i) hc

theorem Measured.right (hc : IsCompact C) : Priced μ C c p (rhs σ R) := by
  intro i
  have hh := (m₀ i _ (hc.image continuous_snd)).comp (D := C) (i := fun _ => Prod.snd)
    (fun _ _ hz => mem_image_of_mem _ hz)
  exact ⟨_,hh.shift R.P (fun n z => σ.act n z.1),fun _ _ _ =>
    shifted_ae R.P (R.row_ae _ _) _⟩

theorem Measured.product (hc : IsCompact C)
    (pair : ∀ i j, T.T x (c.e i) (c.e j) ≠ 0 → p i + p j ≤ d) :
    ScalarCost μ C d (fun n z ω => T.T x (lhs σ R n z ω) (rhs σ R n z ω)) :=
  (m₀.left hc).pair (m₀.right hc) (T.T x) (fun _ h _ => T.middle_zero h _ _)
    (fun _ h _ => T.mem_common.mp h _ _) pair

end QINilpotent.PaperI.Loops
