module

public import QINilpotent.PaperI.CycleParts.Identity

/-! The two estimates for the bilinear terms on a finite cycle. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {S : Action G (Hilbert μ)}
variable {ι : Type*} {I : Finset ι} {a : ι → L} {b : ι → Fourth μ}
    {Y : L} {α : L →ₗ[ℝ] Fourth μ}
    {R : FourthAction S} {h u : Fourth μ} {dh du : L →ₗ[ℝ] Fourth μ}
variable [FiniteDimensional ℝ L] (hS : S.Strong) (law : smoothLaw e)
    (he : Divergence I a b Y α S e) (hu : R.Graph e u du)
    {x : Hilbert μ} {d : L →ₗ[ℝ] Hilbert μ} (hx : S.Graph e x d)
variable {r A B : ℝ}

def directions (I : Finset ι) (a : ι → L) (Y : L) : Set L := insert Y (a '' I)

omit [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L] in
theorem dir_mem (Y : L) {i : ι} (hi : i ∈ I) : a i ∈ directions I a Y :=
  .inr ⟨i,hi,rfl⟩

omit [IsProbabilityMeasure μ] in
theorem triple_bound {p q : Fourth μ} (hp : ‖p‖ ≤ A) (hq : ‖q‖ ≤ B) (hx : ‖x‖ ≤ r) :
    |⟪times p q,x⟫| ≤ A * B * r :=
  (abs_real_inner_le_norm _ _).trans
    (mul_le_mul ((times_bound _ _).trans (mul_le_mul hp hq (norm_nonneg _) ((norm_nonneg _).trans hp)))
      hx (norm_nonneg _) (by have := (norm_nonneg _).trans hp; have := (norm_nonneg _).trans hq; positivity))

omit [IsProbabilityMeasure μ] [FiniteDimensional ℝ L] in
theorem form_bound (b : ι → Fourth μ) (hr : ∀ v ∈ directions I a Y, ‖α v‖ ≤ A)
    (hx : ‖x‖ ≤ B) : |⟪form I a b α,x⟫| ≤ (∑ i ∈ I, ‖b i‖) * A * B := by
  rw [form,sum_inner,Finset.sum_mul,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [mul_comm ‖b i‖ A]
  exact triple_bound (hr _ (dir_mem Y hi)) le_rfl hx

omit [IsProbabilityMeasure μ] [FiniteDimensional ℝ L] in
theorem sum_bound (b : ι → Fourth μ) (hu : ‖u‖ ≤ A)
    (hd : ∀ v ∈ directions I a Y, ‖d v‖ ≤ B) :
    |∑ i ∈ I, ⟪times u (b i),d (a i)⟫| ≤ (∑ i ∈ I, ‖b i‖) * A * B := by
  rw [Finset.sum_mul,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [mul_comm ‖b i‖ A]
  exact triple_bound hu le_rfl (hd _ (dir_mem Y hi))

end QINilpotent.PaperI.Mark
