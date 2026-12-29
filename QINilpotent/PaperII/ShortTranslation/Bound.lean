module

public import QINilpotent.PaperII.ShortTranslation.Line
public import QINilpotent.PaperII.Energy.Conjugates

/-! Record boundedness of the first two genuine layers by compact representatives. A commutator already transferred at the previous stage is invisible in these layers. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Energy
variable {G L V : Type*}
    [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [LocallyCompactSpace G] {B : G ≃ G}
    {J K : ℝ≥0}

noncomputable def pair (g : G) : V × L := (H.horizontal.p g,H.layer 1 (e.exp.symm g))

def TwoBound (U : G → G) : Prop :=
  ∃ S : Set G, IsCompact S ∧ ∀ g, ∃ z ∈ S, pair H (g⁻¹ * U g) = pair H z

omit [IsIsometricSMul G G] [LocallyCompactSpace G] in
theorem TwoBound.first {U : G → G} (h : TwoBound H U) :
    ∃ C : ℝ, ∀ g, ‖H.horizontal.p (U g) - H.horizontal.p g‖ ≤ C := by
  obtain ⟨S,hS,k⟩ := h
  obtain ⟨C,c⟩ := hS.exists_bound_of_continuousOn H.horizontal.cont.continuousOn
  refine ⟨C,fun g => ?_⟩
  obtain ⟨z,hz,eq⟩ := k g
  have he : H.horizontal.p (g⁻¹ * U g) = H.horizontal.p z := congrArg Prod.fst eq
  rw [H.horizontal.add,H.horizontal.inv,neg_add_eq_sub] at he
  rw [he]
  exact c z hz

section
omit [IsIsometricSMul G G] [LocallyCompactSpace G]

theorem pair_mul (x y : G) :
    pair H (x*y) = ((pair H x).1 + (pair H y).1,(pair H x).2 + (pair H y).2 +
      (1/2:ℝ) • e.ad (i (pair H x).1) (i (pair H y).1)) := by
  refine Prod.ext (H.horizontal.add _ _) ?_
  simpa only [pair,ExpChart.product,e.exp.apply_symm_apply,← H.incl_first] using!
    H.layer_product_one (e.exp.symm x) (e.exp.symm y)

theorem pair_mul_eq {x y : G} (h : pair H x = pair H y) (a b : G) :
    pair H (a * (x*b)) = pair H (a * (y*b)) := by
  rw [pair_mul,pair_mul,pair_mul,pair_mul,h]

theorem pair_swap (x y : G) (hy : H.horizontal.p y = 0) :
    pair H (y*x) = pair H (x*y) := by
  rw [pair_mul,pair_mul]
  simp only [pair,hy,map_zero,zero_apply,zero_add,add_zero,smul_zero,add_comm
    (H.layer 1 (e.exp.symm y))]

theorem pair_vanish (x y : G) (hy : H.horizontal.p y = 0) :
    pair H (y*x*(x*y)⁻¹) = pair H 1 := by
  rw [pair_mul,pair_swap H x y hy,← pair_mul,mul_inv_cancel]

end

theorem transfer_two (hf : LipschitzWith K B) {y : G} (hy : H.horizontal.p y = 0)
    (past : ∀ x z, B (y*x*(x*y)⁻¹*z) = y*x*(x*y)⁻¹ * B z) :
    TwoBound H (transfer B y) := by
  refine ⟨_,compact_ball_one D ((K:ℝ) * dist y 1),fun u => ?_⟩
  obtain ⟨x,rfl⟩ := B.surjective u
  refine ⟨(B x)⁻¹ * B (x*y),?_,?_⟩
  · rw [mem_closedBall,← dist_mul_left (B x),mul_inv_cancel_left,mul_one]
    have h := hf.dist_le_mul (x*y) (x*1)
    rwa [dist_mul_left,mul_one] at h
  · have eq := past x (x*y)
    rw [inv_mul_cancel_right] at eq
    rw [show transfer B y (B x) = B (y*x) by simp [transfer],eq,
      pair_mul_eq H (pair_vanish H x y hy),one_mul]

end QINilpotent.PaperII.Short
