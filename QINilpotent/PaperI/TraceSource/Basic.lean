module

public import QINilpotent.PaperI.TraceSource.Data

/-! Infima of the powers of a space of rows on a subgroup. The endpoint one is always admissible. -/
@[expose] public section
namespace QINilpotent.PaperI.Traces
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Loops
variable {Ω G L U ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [AddCommGroup U] [Module ℝ U]
    {T : Triple U ℝ} {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {f : Flag.Frame T ι}

namespace Source
variable (E : Source e S f) {B : Submodule ℝ U} {X Y : Submodule ℝ (Dual ℝ U)}
    {r t s : ℝ} {l : Dual ℝ U} {Z : L}

theorem sub (B : Submodule ℝ U) : E.J B ≤ E.D := by
  intro g hg
  obtain ⟨x,rfl⟩ := e.exp.surjective g
  exact (E.inner x).mpr (((E.over B) x).mp hg).1

theorem raw_group (l : Dual ℝ U) : PowerOn E.D (costs E.u l) 1 :=
  (E.len l).intrinsic (C := E.C) E.inner zero_le_one fun Z _ => E.raw _ Z

theorem raw_derived (hZ : Z ∈ derived e E.N) (l : Dual ℝ U) :
    RayPower e (costs E.u l) Z (1/2) :=
  power_derived E.C E.inner hZ zero_le_one (E.raw_group l)

def budget (B : Submodule ℝ U) (X : Submodule ℝ (Dual ℝ U)) (t : ℝ) :=
  ∀ l ∈ X, PowerOn (E.J B) (costs E.u l) t

noncomputable def exponent (B : Submodule ℝ U) (X : Submodule ℝ (Dual ℝ U)) :=
  threshold (E.budget B X)

theorem one (B : Submodule ℝ U) (X : Submodule ℝ (Dual ℝ U)) : E.budget B X 1 :=
  fun l _ => (E.raw_group l).restrict (E.sub B)

theorem height (B : Submodule ℝ U) (X : Submodule ℝ (Dual ℝ U)) : Height (E.budget B X) :=
  ⟨⟨1,zero_le_one,E.one _ _⟩,fun ht h l hl => (h l hl).raise ht⟩

theorem nonneg (B : Submodule ℝ U) (X : Submodule ℝ (Dual ℝ U)) : 0 ≤ E.exponent B X :=
  (E.height B X).nonneg

theorem at_most_one (B : Submodule ℝ U) (X : Submodule ℝ (Dual ℝ U)) : E.exponent B X ≤ 1 :=
  Height.le zero_le_one (E.one _ _)

theorem above (h : E.exponent B X < t) : E.budget B X t := (E.height _ _).above h

theorem budget_ray (h : E.budget B X t) (ht : 0 ≤ t) (hl : l ∈ X)
    (hZ : Z ∈ E.N) (hm : E.P Z ∈ B) : RayPower e (costs E.u l) Z t :=
  (h _ hl).ray (E.over B) ⟨hZ,hm⟩ ht

theorem ordinary (hZ : Z ∈ E.N) (i : ι) : RayPower e (costs E.u (reading f i)) Z (f.w i:ℝ) :=
  (E.powers.ordinary i).ray E.inner hZ (by rw [← fee_one]; exact fee_nonneg _ _)

theorem regular [Fintype ι] (ht : regularCost T E.D (costs E.u) < t) : prices T E.D (costs E.u) t :=
  (prices_height _ _ _ (by norm_num) (initial_whole E.powers E.rows)).above ht

end Source

end QINilpotent.PaperI.Traces
