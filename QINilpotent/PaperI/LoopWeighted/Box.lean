module

public import QINilpotent.PaperI.LoopWeighted.Family
public import QINilpotent.PaperI.LoopRows.Shift

/-! A bound on compact boxes applies both to incoming coordinates and to the translated fresh increments. -/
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
variable {σ : DyadicLaw G} {a d u : ℝ} {p q : ι → ℝ} {c : Coordinates T ι}
    {B : Set G}

def Measured (σ : DyadicLaw G) (R : Potential S T) (c : Coordinates T ι) (p : ι → ℝ) :=
  ∀ i, BoxCost (p i) (sample σ (R.row (c.r i)))

noncomputable def past (σ : DyadicLaw G) (R : Potential S T) (n : ℕ) (z : G × ℝ) :=
  R.f (σ.act n z.1)

noncomputable def next (σ : DyadicLaw G) (R : Potential S T) (e : ExpChart G L)
    (X : L) (a : ℝ) (n : ℕ) (z : G × ℝ) (ω : Ω) :=
  R.f (e.exp (((2^n:ℝ)^a*z.2) • X)) (R.P.shift (σ.act n z.1) ω)

namespace Measured
variable (h : Measured σ R c p)
include h

theorem incoming (hB : IsCompact B) :
    Priced μ (B ×ˢ Icc (0:ℝ) 1) c p (past σ R) := by
  intro i
  exact ⟨_,(h i B hB).incoming,fun _ _ _ => R.row_ae _ _⟩

theorem fresh (I : Letter e σ S X a) (B : Set G) :
    Priced μ (B ×ˢ Icc (0:ℝ) 1) c p (Loops.next σ R e X a) := by
  intro i
  let path (t : ℝ) := e.exp (t • X)
  have hc : Continuous path := e.exp.continuous.comp (continuous_id.smul continuous_const)
  have hK := h i _ (isCompact_Icc.image hc : IsCompact (path '' Icc 0 1))
  have J := hK.comp (D := B ×ˢ Icc (0:ℝ) 1) (i := fun _ z => path z.2)
    (fun _ _ hz => mem_image_of_mem path hz.2)
  refine ⟨_,J.shift R.P (fun n z => σ.act n z.1),fun n z _ => ?_⟩
  rw [sample,show path z.2 = _ from rfl,I.dilation]
  exact shifted_ae R.P (R.row_ae _ _) _

end Measured

end QINilpotent.PaperI.Loops
