module

public import QINilpotent.PaperI.TransportInner.Rates

/-! A primitive on a single positive line extends to the whole radical subgroup. A basis of its algebra, enlarged by that line, gives a surjective free list. -/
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

open Loops
variable (h : InnerLists C S N m T f k) (reg : e.matches J (region N m T))
    (cost : RadicalCosts T J (rowSize f) s b)
variable [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]
    (red : Reduced T) (hd : Definite T d) (hy : Y ∈ N) (my : m Y = d)
    (len : ∀ l, Length J (rowSize f l))
variable (pass : e.matches K (passiveRegion N m T)) (rates : Ordered.Rates T D J (rowSize f))

namespace InnerLists

include h reg red hd hy my rates

theorem primitive (hl : l ∈ (radical T).dualAnnihilator)
    {p : Hilbert μ} (hp : PolyMoments μ p) (line : ∀ t : ℝ,
      f l (e.exp (t • Y)) = S.T (e.exp (t • Y)) p - p) :
    ∃ x : Hilbert μ, PolyMoments μ x ∧ ∀ g ∈ J, S.T g x - x = f l g := by
  obtain ⟨s,b,cost,lt⟩ := radical_costs rates
  let V := region N m T
  let α := Option (Fin (finrank ℝ V))
  let v := Module.finBasis ℝ V
  let X : α → L := fun j => j.elim Y (V.subtype ∘ v)
  have hx : ∀ j, X j ∈ region N m T := by
    rintro (_|j)
    · exact ⟨hy,show m Y ∈ radical T from my.symm ▸ first_le_radical T hd.1⟩
    exact (v j).property
  have sp : V ≤ Submodule.span ℝ (range X) := by
    intro z hz
    exact basis_first v V.subtype _ (fun j => Submodule.subset_span
      (show V.subtype (v j) ∈ range X from ⟨some j,rfl⟩)) ⟨z,hz⟩
  let W := h.model α
  obtain ⟨sys⟩ := h.provide X (fun j => (hx j).1)
  have hline (t : ℝ) :
      h.row X l (W.e.exp (t • h.vector none)) =
        (action S (h.hom X)).T (W.e.exp (t • h.vector none)) p - p := by
    change f l (h.hom X ((h.model α).e.exp (t • h.vector none))) =
      S.T (h.hom X ((h.model α).e.exp (t • h.vector none))) p - p
    rw [h.image]
    exact line t
  obtain ⟨x,gx,ex⟩ := free_primitive W.H (basis α) sys W.substitution (h.bounds reg cost X hx)
    red cost.le hd (fun j => (hx j).2) (Y := none) my hl lt hp hline
  have onto : J ≤ (h.hom X).range := covers (basis α) C (h.image X) reg sp
  refine ⟨x,gx,fun g hg => ?_⟩
  obtain ⟨z,rfl⟩ := onto hg
  exact (ex z).symm

end InnerLists

end QINilpotent.PaperI.Transport
