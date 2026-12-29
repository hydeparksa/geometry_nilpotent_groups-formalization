module

public import QINilpotent.PaperI.PowerAdapted.Span

/-! Lift a weight basis and add a basis of the kernel of the marking. A prescribed homogeneous direction may be appended, including one with zero marking. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure

variable {L U Z κ : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [AddCommGroup U] [Module ℝ U] [AddCommGroup Z] [Module ℝ Z]
    {t : Triple U Z} {N : Submodule ℝ L} (P : L →ₗ[ℝ] U)
    [FiniteDimensional ℝ L] [Fintype κ] (f : Flag.Frame t κ)
    (onto : Function.Surjective (P.comp N.subtype))

include onto in
theorem adapted_list {Y : L} {r : ℚ} (hy : Y ∈ N) (hr : r ∈ Icc (1/2:ℚ) 1)
    (hh : P Y ∈ f.layer r) :
    ∃ (n : ℕ) (X : Option (κ ⊕ Fin n) → L) (w : Option (κ ⊕ Fin n) → ℚ),
      (∀ j, X j ∈ N) ∧ N ≤ Submodule.span ℝ (range X) ∧ Marks f (P ∘ X) w ∧
        X none = Y ∧ w none = r := by
  let K := N ⊓ P.ker
  let n := finrank ℝ K
  let b := finBasis ℝ K
  choose z hz using fun j => onto (f.e j)
  have he (j : κ) : P (z j) = f.e j := hz j
  let X : Option (κ ⊕ Fin n) → L :=
    fun o => o.elim Y (Sum.elim (fun j => (z j).val) (fun k => (b k).val))
  let w : Option (κ ⊕ Fin n) → ℚ :=
    fun o => o.elim r (Sum.elim f.w (fun _ => 1))
  let M := Submodule.span ℝ (range X)
  have hK : K ≤ M := by
    intro v hv
    exact basis_first b K.subtype M (fun j =>
      Submodule.subset_span (mem_range.mpr ⟨some (.inr j),rfl⟩)) ⟨v,hv⟩
  refine ⟨n,X,w,?_,?_,⟨?_,?_,?_⟩,rfl,rfl⟩
  · rintro (_|j|k)
    · exact hy
    · exact (z j).property
    · exact (b k).property.1
  · intro y h
    let v := ∑ j, f.e.repr (P y) j • (z j).val
    have vm : v ∈ M := Submodule.sum_mem _ fun j _ =>
      M.smul_mem _ (Submodule.subset_span (mem_range.mpr ⟨some (.inl j),rfl⟩))
    have vn : v ∈ N := Submodule.sum_mem _ fun j _ => N.smul_mem _ (z j).property
    have eq : P v = P y := by
      simp only [v,_root_.map_sum,map_smul,he,Basis.sum_repr]
    have rest : y - v ∈ K := ⟨N.sub_mem h vn,by change P (y-v) = 0; rw [map_sub,eq,sub_self]⟩
    exact sub_add_cancel y v ▸ M.add_mem (hK rest) vm
  · apply top_unique
    rw [← f.e.span_eq]
    apply Submodule.span_mono
    rintro _ ⟨j,rfl⟩
    exact ⟨some (.inl j),he j⟩
  · rintro (_|j|k)
    · exact hh
    · change P (z j) ∈ f.layer (f.w j)
      rw [he]
      exact f.in_layer rfl
    · change P (b k) ∈ f.layer 1
      rw [show P (b k) = 0 from (b k).property.2]
      exact Submodule.zero_mem _
  · rintro (_|j|k)
    · exact hr
    · exact f.bounds j
    · change (1:ℚ) ∈ Icc (1/2:ℚ) 1
      exact ⟨by norm_num,le_rfl⟩

end QINilpotent.PaperI.Powers
