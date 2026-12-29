module

public import QINilpotent.PaperI.EstimateTests.Size
public import QINilpotent.PaperI.NetCover.Maximal

/-! Choose a basis drawn from a bounded spanning family with all coordinates bounded by two. A determinant within a factor two of the supremum is enough. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates.Uniform
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

open Metric

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {v : I → E} {C : ℝ} (pos : 0 ≤ C) (bound : ∀ i, ‖v i‖ ≤ C)
include pos bound

theorem maximal_det {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ E)
    {r : ι → I} (hr : v ∘ r = b) :
    ∃ a : ι → I, 0 < |b.det (v ∘ a)| ∧ ∀ z : ι → I, |b.det (v ∘ z)| ≤ 2 * |b.det (v ∘ a)| := by
  let S := range (fun a : ι → I => |b.det (v ∘ a)|)
  have one : 1 ∈ S := ⟨r,by dsimp only; rw [hr,b.det_self,abs_one]⟩
  have ne : S.Nonempty := ⟨1,one⟩
  have co : Continuous (b.det : (ι → E) → ℝ) := by
    exact Continuous.matrix_det (A := b.toMatrix) (continuous_matrix fun i j =>
      (b.coord i).continuous_of_finiteDimensional.comp (continuous_apply j))
  obtain ⟨D,hD⟩ := (isCompact_closedBall (0 : ι → E) C).exists_bound_of_continuousOn
    co.continuousOn
  have upper : BddAbove S := by
    refine ⟨D,?_⟩
    rintro _ ⟨a,rfl⟩
    dsimp only
    rw [← Real.norm_eq_abs]
    apply hD
    rw [mem_closedBall,dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg pos).mpr fun i => bound _
  have t := le_csSup upper one
  obtain ⟨_,⟨a,rfl⟩,ha⟩ := exists_lt_of_lt_csSup ne (show sSup S / 2 < sSup S by linarith)
  refine ⟨a,by linarith,fun z => ?_⟩
  exact (le_csSup upper (mem_range_self (f := fun a : ι → I => |b.det (v ∘ a)|) z)).trans
    (by linarith)

theorem spanning (span : Submodule.span ℝ (range v) = ⊤) :
    ∃ r ≤ finrank ℝ E, ∃ a : Fin r → I, ∀ i : I, ∃ c : Fin r → ℝ,
      (∀ j, |c j| ≤ 2) ∧ ∑ j, c j • v (a j) = v i := by
  classical
  obtain ⟨ι,f,_,sp,li⟩ := exists_linearIndependent' ℝ v
  have := li.finite
  let _ := Fintype.ofFinite ι
  let d := Fintype.card ι
  let b₀ : Basis ι ℝ E := Basis.mk li (by rw [sp,span])
  let b : Basis (Fin d) ℝ E := b₀.reindex (Fintype.equivFin ι)
  have eq : v ∘ (f ∘ (Fintype.equivFin ι).symm) = b := by
    simp only [b,Basis.coe_reindex,b₀,Basis.coe_mk]
    rfl
  obtain ⟨a,ha,k⟩ := maximal_det pos bound b eq
  have b' := b.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr (abs_pos.mp ha))
  let u := Basis.mk b'.1 b'.2.ge
  refine ⟨d,(finrank_eq_card_basis b₀).ge,a,fun i => ⟨fun j => u.coord j (v i),fun j => ?_,?_⟩⟩
  · have e := LinearMap.congr_fun (b.det_smul_mk_coord_eq_det_update b'.1 b'.2.ge j) (v i)
    have rep : Function.update (v ∘ a) j (v i) = v ∘ Function.update a j i := by
      funext y
      by_cases h : y = j
      · simp [h]
      · simp [h]
    rw [LinearMap.smul_apply,smul_eq_mul,MultilinearMap.toLinearMap_apply,rep] at e
    apply (mul_le_mul_iff_right₀ ha).mp
    rw [← abs_mul,e,mul_comm _ (2:ℝ)]
    exact k _
  simpa only [u,Basis.coord_apply,Basis.coe_mk,Function.comp_apply] using u.sum_repr (v i)

theorem selection :
    ∃ r ≤ finrank ℝ E, ∃ a : Fin r → I, ∀ i : I, ∃ c : Fin r → ℝ,
      (∀ j, |c j| ≤ 2) ∧ ∑ j, c j • v (a j) = v i := by
  let N := Submodule.span ℝ (range v)
  let w (i : I) : N := ⟨v i,Submodule.subset_span (mem_range_self i)⟩
  have s : Submodule.span ℝ (range w) = ⊤ := by
    apply Submodule.map_injective_of_injective N.subtype_injective
    rw [Submodule.map_span,← range_comp,N.map_subtype_top]
    rfl
  obtain ⟨r,hr,a,h⟩ := spanning pos (v := w) bound s
  refine ⟨r,hr.trans N.finrank_le,a,fun i => ?_⟩
  obtain ⟨c,hc,eq⟩ := h i
  exact ⟨c,hc,by simpa only [map_sum,map_smul] using! congrArg N.subtype eq⟩

end QINilpotent.PaperI.Estimates.Uniform
