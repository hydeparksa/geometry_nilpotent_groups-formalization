module

public import QINilpotent.PaperI.LoopInfimum.Basic
public import QINilpotent.PaperI.TraceRows.Result

/-! Single rows and families of rows have a common language for comparing power infima. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
variable {G : Type*} [Group G] [TopologicalSpace G] {J : Subgroup G}
    {w : G → ℝ≥0∞ → ℝ} {a s : ℝ} {L : Type*} [NormedAddCommGroup L]
    [NormedSpace ℝ L] {e : ExpChart G L} {X : L}

theorem group_height (ha : 0 ≤ a) (h : PowerOn J w a) :
    Height (PowerOn J w) :=
  ⟨⟨a,ha,h⟩,fun hle hp => hp.raise hle⟩

theorem ray_height (ha : 0 ≤ a) (h : RayPower e w X a) :
    Height (RayPower e w X) :=
  ⟨⟨a,ha,h⟩,fun hle hp => hp.raise hle⟩

variable {U : Type*} [AddCommGroup U] [Module ℝ U]
    (T : Triple U ℝ) (D : Subgroup G) (f : Dual ℝ U → G → ℝ≥0∞ → ℝ)

def prices (s : ℝ) :=
  ∀ l ∈ (Traces.radical T).dualAnnihilator, PowerOn D (f l) s

noncomputable def regularCost := threshold (prices T D f)

theorem prices_height (ha : 0 ≤ a) (h : prices T D f a) : Height (prices T D f) :=
  ⟨⟨a,ha,h⟩,fun hle hp l hl => (hp l hl).raise hle⟩

theorem row_le_regular (h : Height (prices T D f))
    {l : Dual ℝ U} (hl : l ∈ (Traces.radical T).dualAnnihilator) :
    threshold (PowerOn D (f l)) ≤ regularCost T D f :=
  h.entails fun _ _ hp => hp l hl

theorem regular_le (hs : 0 ≤ s)
    (h : ∀ l ∈ (Traces.radical T).dualAnnihilator, Height (PowerOn D (f l)))
    (bound : ∀ l ∈ (Traces.radical T).dualAnnihilator, threshold (PowerOn D (f l)) ≤ s) :
    regularCost T D f ≤ s := by
  refine Height.bound hs fun _ hlt l hl => ?_
  exact (h l hl).above ((bound l hl).trans_lt hlt)

end QINilpotent.PaperI.Loops
