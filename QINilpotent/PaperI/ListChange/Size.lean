module

public import QINilpotent.PaperI.ListChange.Slice
public import QINilpotent.PaperI.EstimateRapid.Slice

/-! Uniform control of the small-group test in the translating variable. -/
@[expose] public section
namespace QINilpotent.PaperI.Transfer
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace Pointwise
open Scaling Measure PaperII
open scoped CompactlySupported ContDiff

open Estimates

variable {G H L M : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [Group H] [MetricSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup M] [NormedSpace ℝ M]
    {e : ExpChart G L} {d : ExpChart H M} {p : H →* G} (hp : Continuous p)
    (law : smoothLaw e) (law' : smoothLaw d)
    {φ : Kernel d} {ψ : Kernel e} {K : Set L} {y : G}

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
include hp law in
theorem slice_size (φ : Kernel d) {E : Set G} (hE : IsCompact E) (b : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ψ : Kernel e}, SmallTest b 1 ψ →
      ∀ y ∈ E, SmallTest b C (slice hp law φ ψ y) := by
  let F := fun t : L × M => e.product (t.1,d.logHom e p hp t.2)
  have prod : ContDiff ℝ ∞ e.product := law
  have sm : ContDiff ℝ ∞ F :=
    prod.comp (contDiff_fst.prodMk ((d.logHom e p hp).contDiff.comp contDiff_snd))
  obtain ⟨B,hB,q⟩ := compact_jets sm
    ((hE.image e.exp.symm.continuous).prod (value_compact φ).isCompact) b
  obtain ⟨A,hA,hφ⟩ := exists_smallTest φ b
  let C := (b.factorial : ℝ)*1*B^b
  have hc : 0 < C := by unfold C; positivity
  refine ⟨2^b*A*C,by positivity,fun {ψ} hψ y hy => ?_⟩
  apply SmallTest.of_support (slice_supported hp law φ ψ y) (by positivity)
  intro j hj x hx
  let T := fun u => F (e.exp.symm y,u)
  have ht : ContDiff ℝ ∞ T := sm.comp (contDiff_const.prodMk contDiff_id)
  have eq : value (slice hp law φ ψ y) = value φ * (value ψ ∘ T) := by
    funext u
    simp only [value,slice_val,Pi.mul_apply,Function.comp_apply,F,T,ExpChart.product,
      e.exp.apply_symm_apply,ExpChart.exp_logHom]
  have k (i : ℕ) (hi : i ≤ j) : ‖iteratedFDeriv ℝ i (value ψ ∘ T) x‖ ≤ C := by
    have bd (n : ℕ) (hn : 1 ≤ n) (le : n ≤ i) : ‖iteratedFDeriv ℝ n T x‖ ≤ B ^ n := by
      apply (slice_jet sm (e.exp.symm y) x n).trans
      apply (q n (le.trans (hi.trans hj)) _ ⟨mem_image_of_mem _ hy,hx⟩).trans
      simpa only [pow_one] using pow_le_pow_right₀ hB hn
    apply (norm_iteratedFDeriv_comp_le (value_smooth ψ) ht
      (by simp : (i : ℕ∞ω) ≤ ∞) x (fun r hr => hψ r (hr.trans (hi.trans hj)) _) bd).trans
    unfold C
    exact mul_le_mul (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.factorial_le (hi.trans hj))) zero_le_one)
      (pow_le_pow_right₀ hB (hi.trans hj)) (by positivity) (by positivity)
  rw [eq]
  apply (norm_iteratedFDeriv_mul_le (value_smooth φ) ((value_smooth ψ).comp ht)
    x (by simp : (j : ℕ∞ω) ≤ ∞)).trans
  exact leibniz_bound hj (f := fun i => ‖iteratedFDeriv ℝ i (value φ) x‖)
    (g := fun i => ‖iteratedFDeriv ℝ i (value ψ ∘ T) x‖)
    (fun i hi => ⟨norm_nonneg _,hφ i (hi.trans hj) x⟩)
    (fun i hi => ⟨norm_nonneg _,k i hi⟩)

end QINilpotent.PaperI.Transfer
