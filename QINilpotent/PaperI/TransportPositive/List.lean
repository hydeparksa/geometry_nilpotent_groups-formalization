module

public import QINilpotent.PaperI.TransportPositive.Alternative

/-! Forming a spanning list from lifts of a trace relation and a basis over the radical. The lift may be redundant. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Detection Scaling Measure Geometry
open Estimates Transfer Areas Powers Traces

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
variable {L : Type*} {ρ : L → Module.End ℝ U}
variable [AddCommGroup L] [Module ℝ L] [FiniteDimensional ℝ L] {J : Submodule ℝ L}
    {m : L →ₗ[ℝ] U} {B : Submodule ℝ U} {ι : Type} [Fintype ι]

def TraceVanishes (T : Triple U ℝ) (ρ : L → Module.End ℝ U) (J : Submodule ℝ L)
    (m : L →ₗ[ℝ] U) :=
  ∀ B : Submodule ℝ U, radical T ≤ B → Stable ρ B →
    ∀ {ι : Type} [Fintype ι] (X : ι → L),
      Submodule.span ℝ (Set.range X) = J ⊓ B.comap m → Traces.Condition T (m ∘ X) →
      mixed T B = ⊥

theorem over_radical (T : Triple U ℝ) (J : Submodule ℝ L) (m : L →ₗ[ℝ] U) :
    ∃ (ι : Type) (_ : Fintype ι) (X : ι → L),
      Submodule.span ℝ (Set.range X) = J ⊓ (radical T).comap m ∧ Traces.Condition T (m ∘ X) := by
  let W := J ⊓ (radical T).comap m
  let b := Module.finBasis ℝ W
  refine ⟨_,inferInstance,W.subtype ∘ b,?_,?_⟩
  · rw [Set.range_comp,Submodule.span_image,b.span_eq,Submodule.map_subtype_top]
  intro s hs
  apply Finset.sum_eq_zero
  intro i _
  rw [T.skew,neg_eq_zero]
  exact passive_left hs (show m (b i) ∈ radical T from (b i).property.2) _

theorem trace_list (onto : ∀ u, ∃ x ∈ J, m x = u) {v : ι → U}
    (hv : Traces.Condition T v) :
    ∃ (κ : Type) (_ : Fintype κ) (X : κ → L),
      Submodule.span ℝ (Set.range X) =
        J ⊓ (radical T ⊔ Submodule.span ℝ (Set.range v)).comap m ∧
        Traces.Condition T (m ∘ X) := by
  obtain ⟨κ,inst,Y,hY,cY⟩ := over_radical T J m
  choose Z hZ eZ using fun i => onto (v i)
  have h : Submodule.span ℝ (Set.range Z) ≤ J := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hZ i
  have e : Submodule.map m (Submodule.span ℝ (Set.range Z)) =
      Submodule.span ℝ (Set.range v) := by
    rw [Submodule.map_span,← Set.range_comp,show m ∘ Z = v from funext eZ]
  refine ⟨κ ⊕ ι,inferInstance,Sum.elim Y Z,?_,?_⟩
  · rw [Set.Sum.elim_range,Submodule.span_union,hY,← e]
    apply le_antisymm
    · refine sup_le ?_ ?_
      · exact inf_le_inf_left _ (Submodule.comap_mono le_sup_left)
      exact le_inf h (Submodule.map_le_iff_le_comap.mp le_sup_right)
    intro x hx
    obtain ⟨y,hy,z,hz,t⟩ := Submodule.mem_sup.mp (show m x ∈ _ from hx.2)
    obtain ⟨w,hw,rfl⟩ := Submodule.mem_map.mp hz
    refine Submodule.mem_sup.mpr ⟨x-w,⟨J.sub_mem hx.1 (h hw),?_⟩,w,hw,sub_add_cancel _ _⟩
    change m (x-w) ∈ radical T
    rwa [map_sub,← t,add_sub_cancel_right]
  intro s hs
  rw [Fintype.sum_sum_type]
  simpa only [Function.comp_apply,Sum.elim_inl,Sum.elim_inr,eZ,add_zero] using
    congrArg₂ (· + ·) (cY s hs) (hv s hs)

end QINilpotent.PaperI.Transport
