module

public import QINilpotent.PaperI.MovingError.Relative

/-! Recovering ordinary logarithmic differences from right division on a compact set. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric
open scoped NNReal

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} {D : CentralFiltration d m} (Q : Split D)

theorem rel_recover {K : Set M} (hK : IsCompact K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K, ∀ y ∈ K,
      ‖x - y‖ ≤ B * ‖relative Q (x,y)‖ := by
  let S := insert (0:M) (relative Q '' (K ×ˢ K))
  have hs : IsCompact S := ((hK.prod hK).image (rel_poly Q).continuous).insert _
  have s := Q.poly_zero.smooth.of_le (m := 1) (by simp)
  obtain ⟨B,hB⟩ := s.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (hs.prod hK)
  refine ⟨B,B.coe_nonneg,fun x hx y hy => ?_⟩
  have hh := hB.dist_le_mul (relative Q (x,y),y)
    ⟨Or.inr (mem_image_of_mem _ (show (x,y) ∈ K ×ˢ K from ⟨hx,hy⟩)),hy⟩
    (0,y) ⟨Or.inl rfl,hy⟩
  have he : Q.prod 0 (relative Q (x,y)) y = x := by
    rw [relative,Q.assoc,Q.prod_neg,Q.prod_right]
  rw [← dist_eq_norm]
  simpa only [he,Q.prod_left,Prod.dist_eq,dist_zero_right,dist_self,
    max_eq_left (norm_nonneg _)] using hh

theorem error_constants (A : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y a b : M,
      gauge Q x ≤ 2*A → gauge Q y ≤ 2*A → gauge Q a ≤ 2*A → gauge Q b ≤ 2*A →
      Q.pr 0 a = Q.pr 0 b → ∀ t ∈ Icc (0:ℝ) 1,
      dist (relative Q (addStep Q x a t,addGraded Q y b t)) (relative Q (x,y)) ≤ C*t^2 := by
  obtain ⟨C,hC,h⟩ := increment_bound Q (gauge_compact Q (2*A))
  exact ⟨C,hC,fun x y a b hx hy ha hb => h x hx y hy a ha b hb⟩

end QINilpotent.PaperI.Moving
