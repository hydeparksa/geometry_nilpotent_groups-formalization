module

public import QINilpotent.PaperI.CycleWindow.Conclusion

/-! The two terms of each exterior product as one finite list of directions. -/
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
namespace Chain
variable (z : Chains L) (θ : Dual ℝ L) (B α : L →ₗ[ℝ] Fourth μ)

noncomputable def indices := z.support ×ˢ (Finset.univ : Finset (Fin 2))
noncomputable def direction (i : (L × L) × Fin 2) := ![i.1.1,i.1.2] i.2
noncomputable def coeff (i : (L × L) × Fin 2) :=
  ![z i.1 • B i.1.2,-(z i.1 • B i.1.1)] i.2

noncomputable def Y := read (fun a b => θ a • b - θ b • a) z

noncomputable def wedge (α B : L →ₗ[ℝ] Fourth μ) (a b : L) :=
  times (α a) (B b) - times (α b) (B a)

omit [IsProbabilityMeasure μ] in
theorem form_eq : form (indices z) direction (coeff z B) α = read (wedge α B) z := by
  rw [form,indices,Finset.sum_product,read_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp [direction,coeff,wedge,Fin.sum_univ_two,sub_eq_add_neg]

theorem test_eq (d : L →ₗ[ℝ] Hilbert μ) :
    ∑ i ∈ indices z, ⟪embed (coeff z B i),d (direction i)⟫ =
      ∑ i ∈ z.support, z i * (⟪embed (B i.2),d i.1⟫ - ⟪embed (B i.1),d i.2⟫) := by
  rw [indices,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i _
  simp [direction,coeff,Fin.sum_univ_two,inner_neg_left,real_inner_smul_left,mul_add,sub_eq_add_neg]

end Chain

end QINilpotent.PaperI.Mark
