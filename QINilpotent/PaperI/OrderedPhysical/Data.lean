module

public import QINilpotent.PaperI.OrderedDescent.Primitive
public import QINilpotent.PaperI.OrderedPhysical.Markings
public import QINilpotent.PaperI.LoopList.Free

/-! A single choice of inner lifts suffices for all our lists. A ray
estimate transfers in both directions along the free marking map. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Ordered
open Cuts Mark Scaling Areas Transfer Powers Traces Transport Geometry
open scoped Classical
variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    [Fintype ι] [DecidableEq ι] {F : Transport.Frame T ι}
    {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L] {e : ExpChart G L}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Action G (Hilbert μ)} {f : Dual ℝ U → G → Hilbert μ}
    {c k : ℕ} {C : CentralFiltration e c}

/-- The measured first rows on a chosen set of inner lifts. -/
structure Data (C : CentralFiltration e c) (S : Action G (Hilbert μ))
    (F : Transport.Frame T ι) (f : Dual ℝ U → G → Hilbert μ) (k : ℕ) where
  step : c ≤ k
  pos : 0 < k
  lift : U → L
  red : Reduced T
  t : ℝ
  s : ℝ
  nonneg : 0 ≤ t
  half : t < 1/2
  third : s < 1/3
  raw : ∀ l x, RayPower e (fun g p => size p (f l g)) (lift x) 1
  regular : ∀ x j, RayPower e (fun g p => size p (f (F.x j) g)) (lift x) t
  passive : ∀ x ∈ radical T, ∀ j, RayPower e (fun g p => size p (f (F.x j) g)) (lift x) s
  measured : ∀ x ∈ radical T, ∀ l ∈ T.common.dualAnnihilator, ∀ b : ℝ, 2/3 < b →
    RayPower e (fun g p => size p (f l g)) (lift x) b
  exclude : ∀ j, (∃ p : Hilbert μ, PolyMoments μ p ∧ ∀ t : ℝ,
    f (F.x j) (e.exp (t • lift F.d)) = S.T (e.exp (t • lift F.d)) p - p) → False

namespace Data
variable (b : Data C S F f k) {α : Type*} [Fintype α]
    (m : α → U)

noncomputable abbrev model (α : Type*) [Fintype α] :=
  Geometry.Free.model (α → ℝ) b.pos

noncomputable abbrev basis (α : Type*) [Fintype α] := Pi.basisFun ℝ α

noncomputable abbrev hom : (b.model α).G →* G :=
  (b.model α).hom C b.step ((basis α).constr ℝ (b.lift ∘ m))

noncomputable abbrev rows (l : Dual ℝ U) (g : (b.model α).G) : Hilbert μ :=
  f l (b.hom m g)

noncomputable abbrev vector (j : α) : (b.model α).L :=
  (b.model α).i (basis α j)

abbrev Comparison := Powers.System (action S (b.hom m)) (b.model α).e b.vector m T (b.rows m)

def Represents (α : Type*) [Fintype α] := ∀ m : α → U, Nonempty (b.Comparison m)

theorem power (a : α) (l : Dual ℝ U) (d : ℝ) :
    Ray (b.model α).e (b.rows m) (b.vector a) l d ↔
      RayPower e (fun g p => size p (f l g)) (b.lift (m a)) d :=
  power_on_letter C (b.model α) (basis α) (b.lift ∘ m) b.step
    (w := fun g p => size p (f l g)) a

theorem raw_rows : RawRows (b.model α).e b.vector (b.rows m) :=
  fun l j => (b.power m j l 1).mpr (b.raw _ _)

end Data

end Ordered

end QINilpotent.PaperI
