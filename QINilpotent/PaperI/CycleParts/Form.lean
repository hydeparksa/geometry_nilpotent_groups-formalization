module

public import QINilpotent.PaperI.CycleFour.Extend

/-! The scalar cycle equation as one finite divergence identity. -/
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
variable {ι : Type*} (I : Finset ι) (a : ι → L) (b : ι → Fourth μ)
    (Y : L) (α : L →ₗ[ℝ] Fourth μ)
    {R : FourthAction S} {h u : Fourth μ} {dh du : L →ₗ[ℝ] Fourth μ}

noncomputable def form (p : L →ₗ[ℝ] Fourth μ) : Hilbert μ :=
  ∑ i ∈ I, times (p (a i)) (b i)

omit [IsProbabilityMeasure μ] in
theorem form_sub (q : L →ₗ[ℝ] Fourth μ) :
    form I a b (α-q) = form I a b α - form I a b q := by
  unfold form
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [LinearMap.sub_apply,times_comm _ (b i),
    map_sub,times_comm (b i),times_comm (b i)]

def Divergence (S : Action G (Hilbert μ)) (e : ExpChart G L) :=
  ∀ x d, S.Graph e x d → ∑ i ∈ I, ⟪embed (b i),d (a i)⟫ = ⟪embed (α Y),x⟫

noncomputable def productD (h u : Fourth μ) (dh du : L →ₗ[ℝ] Fourth μ) :=
  (times u).toLinearMap.comp dh + (times h).toLinearMap.comp du

omit [IsTopologicalGroup G] in
theorem product_graph (hg : R.Graph e h dh) (hu : R.Graph e u du) :
    S.Graph e (times h u) (productD h u dh du) := by
  intro x
  have he := (hg x).prod (hu x)
  rw [times_comm (dh x)] at he
  exact he

omit [IsTopologicalGroup G] in
theorem Divergence.product (he : Divergence I a b Y α S e)
    (hu : R.Graph e u du) (hg : R.Graph e h dh) :
    ∑ i ∈ I, ⟪times u (b i),embed (dh (a i))⟫ =
      ⟪times u (α Y) - form I a b du,embed h⟫ := by
  have hx := he _ _ (product_graph hg hu)
  have sw (v x y : Fourth μ) : ⟪embed v,times x y⟫ = ⟪times x v,embed y⟫ := by
    rw [← times_swap,times_comm v]
  simp only [productD,LinearMap.add_apply,LinearMap.comp_apply,ContinuousLinearMap.coe_coe,
    inner_add_right,sw,Finset.sum_add_distrib] at hx
  have tr (z y : Fourth μ) : ⟪times h z,embed y⟫ = ⟪times y z,embed h⟫ := by
    rw [times_swap,real_inner_comm,times_comm z]
  simp_rw [tr] at hx
  rw [form,inner_sub_left,sum_inner,eq_sub_iff_add_eq]
  exact hx

end QINilpotent.PaperI.Mark
