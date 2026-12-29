module

public import QINilpotent.PaperI.TransportInner.Exclusion

/-! Paper I §12, Proposition commute. Compare a passive mark and an arbitrary radical mark on a three-letter free group. -/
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
variable (onto : ∀ x, ∃ X ∈ N, m X = x) (zero : Ordered.NoPrimitive e S N m T d f)
include h reg red hd rates onto zero

theorem commutes {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (P : Representatives T E) : P.Commutes hd := by
  intro s hs r hr
  obtain ⟨Y,hy,my⟩ := onto d
  obtain ⟨I,hi,mi⟩ := onto s
  obtain ⟨J,hj,mj⟩ := onto r
  let X : Option Bool → L := fun o => o.elim Y (fun j => cond j I J)
  have hx : ∀ j, X j ∈ region N m T := by
    rintro (_|_|_)
    · exact ⟨hy,show m Y ∈ radical T from my.symm ▸ first_le_radical T hd.1⟩
    · exact ⟨hj,show m J ∈ radical T from mj.symm ▸ hr⟩
    exact ⟨hi,show m I ∈ radical T from mi.symm ▸ first_le_radical T hs⟩
  let W := h.model (Option Bool)
  obtain ⟨sys⟩ := h.provide X (fun j => (hx j).1)
  obtain ⟨a,b,cost,lt⟩ := radical_costs rates
  rw [← mi,← mj]
  exact free_commute W.H (basis (Option Bool)) sys W.substitution (h.bounds reg cost X hx)
    red cost.le hd (fun j => (hx j).2) (Y := none) my lt P
    (h.exclude_line zero X none hy my) (some true) (some false) (mi.symm ▸ hs)

theorem pr_commute {ρ : L → Module.End ℝ U} (a : Compatible T ρ) :
    (∃ (n : ℕ) (F : Frame T (Fin n)), F.d = d) ∧ ∀ l x, ρ l x ∈ radical T := by
  obtain ⟨P⟩ := representatives T
  exact P.conclusion hd a (h.commutes reg red hd rates onto zero P)

end InnerLists

end QINilpotent.PaperI.Transport
