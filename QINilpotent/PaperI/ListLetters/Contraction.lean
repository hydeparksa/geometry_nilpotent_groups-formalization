module

public import QINilpotent.PaperI.ListLetters.Law

/-! Geometrically contracting directions form a Lie subalgebra. Passing
from a spanning family to one operator bound uses finite dimension. -/
@[expose] public section
namespace QINilpotent.PaperI.Transfer
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Measure PaperII
open scoped CompactlySupported

variable {G L V ι : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {σ : DyadicLaw G} {w : ι → L} {a : ι → ℝ}
    {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ} {H : Stratified e D i c}

namespace DyadicLaw

variable (σ : DyadicLaw G) (e : ExpChart G L) {ρ : ℝ}

noncomputable def contracting (ρ : ℝ) : Submodule ℝ L where
  carrier := {x | ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖σ.linear e (-(n : ℤ)) x‖ ≤ C * ρ ^ n}
  add_mem' := by
    rintro x y ⟨A,ha,a⟩ ⟨B,hb,b⟩
    refine ⟨A+B,add_nonneg ha hb,fun n => ?_⟩
    rw [map_add,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (a n) (b n))
  zero_mem' := ⟨0,le_rfl,fun _ => by simp⟩
  smul_mem' := by
    rintro r y ⟨A,ha,a⟩
    refine ⟨‖r‖*A,mul_nonneg (norm_nonneg _) ha,fun n => ?_⟩
    rw [map_smul,norm_smul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (a n) (norm_nonneg _)

theorem ad_mem (law : smoothLaw e) (hr : 0 ≤ ρ) (hd : ρ < 1)
    {x y : L} (hx : x ∈ σ.contracting e ρ) (hy : y ∈ σ.contracting e ρ) :
    e.ad x y ∈ σ.contracting e ρ := by
  obtain ⟨A,ha,a⟩ := hx
  obtain ⟨B,hb,b⟩ := hy
  refine ⟨‖e.ad‖ * A * B,by positivity,fun n => ?_⟩
  have eq (m : ℤ) : σ.linear e m (e.ad x y) = e.ad (σ.linear e m x) (σ.linear e m y) :=
    ExpChart.logHom_ad law law (σ.act m) (σ.cont m) x y
  rw [eq,mul_assoc]
  apply (e.ad.le_opNorm₂ _ _).trans
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    ((a n).trans (mul_le_of_le_one_right ha (pow_le_one₀ hr hd.le))) (norm_nonneg e.ad))
    (b n) (norm_nonneg _) (mul_nonneg (norm_nonneg e.ad) ha)

omit [IsTopologicalGroup G] in
theorem uniform [FiniteDimensional ℝ L] (h : σ.contracting e ρ = ⊤)
    (hr : 0 ≤ ρ) (hd : ρ < 1) : ∃ C, Shrinks σ e C ρ := by
  let b := Module.finBasis ℝ L
  have k (j) : b j ∈ σ.contracting e ρ := h.symm ▸ Submodule.mem_top
  choose A ha a using fun j => (show ∃ C : ℝ, 0 ≤ C ∧
    ∀ n : ℕ, ‖σ.linear e (-(n : ℤ)) (b j)‖ ≤ C * ρ ^ n from k j)
  let c := fun j => (b.coord j).toContinuousLinearMap
  refine ⟨∑ j, ‖c j‖ * A j,Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (ha j),
    hr,hd,fun i j ij g => ?_⟩
  let n := (i-j).natAbs
  have eq : i-j = -(n : ℤ) := by dsimp [n]; omega
  have ev : e.exp.symm (σ.act (i-j) g) = σ.linear e (-(n : ℤ)) (e.exp.symm g) := by
    apply e.exp.injective
    simp only [σ.linear_exp,e.exp.apply_symm_apply,eq]
  rw [ev,← b.sum_repr (e.exp.symm g)]
  simp only [_root_.map_sum,map_smul]
  rw [b.sum_repr,Finset.sum_mul,Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun r _ => ?_
  rw [norm_smul]
  exact (mul_le_mul ((c r).le_opNorm (e.exp.symm g)) (a r n) (norm_nonneg _)
    (by positivity)).trans_eq (by unfold decay; dsimp [n]; ring)

end DyadicLaw

end QINilpotent.PaperI.Transfer
