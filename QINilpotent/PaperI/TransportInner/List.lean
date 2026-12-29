module

public import QINilpotent.PaperI.TransportEqual.Free
public import QINilpotent.PaperI.TransportEqual.Mixed
public import QINilpotent.PaperI.LoopList.Free

/-! The actual hypotheses on the inner algebra for Lemma equal. Finite lists are unrestricted, including redundant and zero letters. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Detection Scaling Measure Geometry
open Estimates Transfer Areas Powers Traces

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
variable {G L Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {N : Submodule ℝ L} {m : L →ₗ[ℝ] U} {f : Dual ℝ U → G → Hilbert μ}
    {c k : ℕ} {C : CentralFiltration e c}
    {D J K : Subgroup G} {s b t : ℝ} {d : U} {Y : L} {l : Dual ℝ U}

abbrev region (N : Submodule ℝ L) (m : L →ₗ[ℝ] U) (T : Triple U ℝ) :=
  N ⊓ (radical T).comap m

abbrev passiveRegion (N : Submodule ℝ L) (m : L →ₗ[ℝ] U) (T : Triple U ℝ) :=
  N ⊓ T.first.comap m

structure InnerLists (C : CentralFiltration e c) (S : Action G (Hilbert μ))
    (N : Submodule ℝ L) (m : L →ₗ[ℝ] U) (T : Triple U ℝ)
    (f : Dual ℝ U → G → Hilbert μ) (k : ℕ) : Prop where
  step : c ≤ k
  pos : 0 < k
  raw : ∀ l, ∀ Y ∈ N, RayPower e (rowSize f l) Y 1
  provide : ∀ {α : Type} [Fintype α] (X : α → L), (∀ j, X j ∈ N) →
    let W := Geometry.Free.model (α → ℝ) pos
    let v := Pi.basisFun ℝ α
    let r := W.hom C step (v.constr ℝ X)
    Nonempty (System (action S r) W.e (fun j => W.i (v j))
      (fun j => m (X j)) T (fun l g => f l (r g)))

namespace InnerLists

variable (h : InnerLists C S N m T f k) {α : Type} [Fintype α] (X : α → L)

noncomputable abbrev model (α : Type) [Fintype α] := Geometry.Free.model (α → ℝ) h.pos

noncomputable abbrev basis (α : Type) [Fintype α] := Pi.basisFun ℝ α

noncomputable abbrev hom := (h.model α).hom C h.step ((basis α).constr ℝ X)

noncomputable abbrev row (l : Dual ℝ U) (g : (h.model α).G) : Hilbert μ := f l (h.hom X g)

noncomputable abbrev vector (j : α) := (h.model α).i (basis α j)

theorem power (j : α) (l : Dual ℝ U) (r : ℝ) :
    RayPower (h.model α).e (rowSize (h.row X) l) (h.vector j) r ↔
      RayPower e (rowSize f l) (X j) r :=
  power_on_letter C (h.model α) (basis α) X h.step (w := rowSize f l) j

theorem raw_rows (hx : ∀ j, X j ∈ N) :
    RawRows (h.model α).e h.vector (h.row X) :=
  fun l j => (h.power X j l 1).mpr (h.raw l _ (hx j))

theorem image (j : α) (t : ℝ) :
    h.hom X ((h.model α).e.exp (t • h.vector j)) = e.exp (t • X j) :=
  (h.model α).letter C h.step (basis α) X j t

end InnerLists

end QINilpotent.PaperI.Transport
