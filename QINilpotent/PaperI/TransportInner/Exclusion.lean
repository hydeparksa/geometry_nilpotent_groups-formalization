module

public import QINilpotent.PaperI.TransportInner.Primitive

/-! Paper I §12, exclusion. The short-pair lemma kills any regular row that possesses a primitive on the positive flow. This remains true on lists containing further marks outside the radical. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Detection Scaling Measure Geometry
open Estimates Transfer Areas Powers Traces

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
universe u
variable {L Ω : Type u} {G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {N : Submodule ℝ L} {m : L →ₗ[ℝ] U} {f : Dual ℝ U → G → Hilbert μ}
    {c k : ℕ} {C : CentralFiltration e c}
    {D J K : Subgroup G} {s b t : ℝ} {d : U} {Y : L} {l : Dual ℝ U}

open Loops
variable (h : InnerLists C S N m T f k) (reg : e.matches J (region N m T))
    (cost : RadicalCosts T J (rowSize f) s b)
variable [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]
    (red : Reduced T) (hd : Definite T d) (hy : Y ∈ N) (my : m Y = d)
    (len : ∀ l, Length J (rowSize f l))
variable (pass : e.matches K (passiveRegion N m T)) (rates : Ordered.Rates T D J (rowSize f))

namespace InnerLists

include h red hd in
theorem no_primitive {ρ : L → Module.End ℝ U} {A : Submodule ℝ U → Subgroup G}
    (short : Short T ρ S A f (rowSize f)) (stable : Stable ρ (radical T))
    (over : e.matches (A (radical T)) (region N m T))
    (rates : Ordered.Rates T D (A (radical T)) (rowSize f)) :
    Ordered.NoPrimitive e S N m T d f := by
  rintro Y hy my l hl ⟨p,hp,line⟩
  exact short.no_primitive red hd stable rates hl
    (h.primitive over red hd hy my rates hl hp line)

omit [FiniteDimensional ℝ U] [IsProbabilityMeasure μ] in
theorem exclude_line (zero : Ordered.NoPrimitive e S N m T d f)
    {α : Type} [Fintype α] (X : α → L) (j : α) (hx : X j ∈ N) (my : m (X j) = d) :
    ExcludeLine (h.model α).e (action S (h.hom X)) T (h.vector j) (h.row X) := by
  rintro l hl ⟨p,hp,line⟩
  refine zero _ hx my l hl ⟨p,hp,fun t => ?_⟩
  rw [← h.image X j t]
  exact line t

end InnerLists

end QINilpotent.PaperI.Transport
