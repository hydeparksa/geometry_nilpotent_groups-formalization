module

public import QINilpotent.PaperI.TraceSource.Basic

/-! A return on every ordinary spatial flow gives an intrinsic power on the subgroup. Row sums and projections preserve it. -/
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

theorem budget_span {K : Set (Dual ℝ U)} (ht : 0 ≤ t)
    (h : ∀ l ∈ K, PowerOn (E.J B) (costs E.u l) t) :
    E.budget B (Submodule.span ℝ K) t :=
  fun _ hl => (E.rows.restrict (E.sub B)).span ht h hl

theorem budget_sup (h : E.budget B X t) (j : E.budget B Y t) : E.budget B (X ⊔ Y) t := by
  intro l hl
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hl
  exact ((h x hx).add (j y hy)).mono ((E.rows.restrict (E.sub B)).add x y)

theorem budget_outer (h : E.budget B (second T B) t) (j : E.budget B (third T B) t) :
    E.budget B (outer T B) t := fun _ hl => E.budget_sup j h _ (outer_le hl)

theorem ordinary_intrinsic (ht : 0 ≤ t)
    (h : ∀ Z ∈ E.N, E.P Z ∈ B → RayPower e (costs E.u l) Z t) :
    PowerOn (E.J B) (costs E.u l) t :=
  (sub_length (E.len l) (E.sub B)).intrinsic (C := E.C) (E.over B) ht fun _ hz =>
    h _ hz.1 hz.2

theorem lower (ht : 0 ≤ t) (h : E.budget B X t) : E.exponent B X ≤ t :=
  Height.le ht h

theorem raised (h : E.budget B X t) (ht : t ≤ s) : E.budget B X s :=
  (E.height _ _).mono ht h

theorem budget_below (h : E.exponent B X < t) (ht : t ≤ s) : E.budget B X s :=
  E.above (h.trans_le ht)

theorem capped (h : E.exponent B X ≤ t) (he : t < s) : E.budget B X (min 1 s) := by
  rcases le_total 1 s with h₁ | h₁
  · rw [min_eq_left h₁]; exact E.one _ _
  rw [min_eq_right h₁]
  exact E.above (h.trans_lt he)

end Source

end QINilpotent.PaperI.Traces
