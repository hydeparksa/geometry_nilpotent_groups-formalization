module

public import QINilpotent.PaperI.CycleParts.Norms

/-! At the critical exponent a product of one second and two fourth moments suffices. -/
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
variable (hr : 0 < r) (ha : ‖x‖ ≤ r * A)
    (hd : ∀ v ∈ directions I a Y, ‖d v‖ ≤ A / r^2)
    (hb : ‖u‖ ≤ r * B)
    (hw : ∀ v ∈ directions I a Y, ‖(α-du) v‖ ≤ B / r^2)

noncomputable def cost (m r A B : ℝ) := 2 * m * (1/r) * A * B + 2 * A * B^2

theorem cost_bound {w x y z m : ℝ} (hr : 0 < r) (hw : |w| ≤ m * (B/r^2) * (r*A))
    (hx : |x| ≤ m * (r*B) * (A/r^2)) (hy : |y| ≤ r*B * (B/r^2) * (r*A))
    (hz : |z| ≤ r*B * (r*B) * (A/r^2)) :
    |w - x + y - (1/2 : ℝ)*z| ≤ cost m r A B := by
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  have he : cost m r A B = m * (B/r^2) * (r*A) + m * (r*B) * (A/r^2) +
      r*B * (B/r^2) * (r*A) + r*B * (r*B) * (A/r^2) := by
    unfold cost
    field_simp
    ring
  rw [he]
  linarith [abs_add_le (w-x) y,abs_sub w x,abs_nonneg z]

include he hS law hu hx hr ha hd hb hw in
theorem cycle_bound : |⟪form I a b α,x⟫| ≤ cost (∑ i ∈ I, ‖b i‖) r A B := by
  rw [cycleibp hS law he hu hx]
  have hy : Y ∈ directions I a Y := .inl rfl
  exact cost_bound hr (form_bound b hw ha) (sum_bound b hb hd)
    (triple_bound hb (hw _ hy) ha) (triple_bound hb hb (hd _ hy))

include he hS law hu hr hb hw in
theorem diag_bound (ha : ‖embed u‖ ≤ r * A) :
    |⟪form I a b α,embed u⟫| ≤ cost (∑ i ∈ I, ‖b i‖) r A B := by
  have hh := cycle_diag hS law he hu
  have hy : Y ∈ directions I a Y := .inl rfl
  have h₁ := form_bound b hw ha
  have h₂ := triple_bound hb (hw _ hy) ha
  have heq : cost (∑ i ∈ I, ‖b i‖) r A B =
      2 * ((∑ i ∈ I, ‖b i‖) * (B/r^2) * (r*A)) + 2 * (r*B * (B/r^2) * (r*A)) := by
    unfold cost
    field_simp
  rw [heq]
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith

end QINilpotent.PaperI.Mark
