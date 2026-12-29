module

public import QINilpotent.PaperI.ScaleMoments.Polynomial

/-! A polynomial on a random input requires only one sufficiently high input moment for each output exponent. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Filter Topology MeasureTheory
open scoped ENNReal Pointwise

variable {Ω E F I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {f g : I → Ω → E} {h : I → Ω → F}
    {l : Filter I} {m : Filter J} {a b : E} {d : F} {p : ℝ≥0∞}
variable [IsProbabilityMeasure μ] [NormedSpace ℝ E] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E]

def Controlled (μ : Measure Ω) (A : E → F) (p q : ℝ≥0∞) := ∀ R : ℝ, ∃ M : ℝ,
  ∀ u : Ω → E, HasMoments μ u → lpNorm u q μ ≤ R → lpNorm (fun ω => A (u ω)) p μ ≤ M

omit [NormedSpace ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ E] in
theorem Controlled.increase {A : E → F} {q r : ℝ≥0∞}
    (h : Controlled μ A p q) (hq : q ≤ r) (ht : r ≠ ∞) : Controlled μ A p r := by
  intro R
  obtain ⟨M,hM⟩ := h R
  exact ⟨M,fun u hu hr => hM u hu ((mono hq (hu r ht)).trans hr)⟩

theorem poly_bound (μ : Measure Ω) [IsProbabilityMeasure μ] {A : E → F} (hA : PolynomialMap A)
    (hp : 1 ≤ p) (ht : p ≠ ∞) : ∃ q, 1 ≤ q ∧ q ≠ ∞ ∧ Controlled μ A p q := by
  induction hA generalizing p with
  | const v => exact ⟨p,hp,ht,fun _ => ⟨‖v‖,fun _ _ _ => (lp_const hp _).le⟩⟩
  | add h k ih ik =>
    obtain ⟨q,hq,tq,bq⟩ := ih hp ht
    obtain ⟨r,_,tr,br⟩ := ik hp ht
    have tw : max q r ≠ ∞ := (max_lt (lt_top_iff_ne_top.mpr tq) (lt_top_iff_ne_top.mpr tr)).ne
    refine ⟨_,hq.trans (le_max_left q r),tw,fun R => ?_⟩
    obtain ⟨M,hm⟩ := bq.increase (le_max_left _ r) tw R
    obtain ⟨N,hn⟩ := br.increase (le_max_right q _) tw R
    refine ⟨M+N,fun u hu hr => ?_⟩
    exact (lpNorm_add_le ((hu.poly h) p ht) hp).trans (add_le_add (hm u hu hr) (hn u hu hr))
  | factor v h ih =>
    have h2 : 1 ≤ 2*p := hp.trans (le_mul_of_one_le_left' (by norm_num))
    obtain ⟨q,hq,tq,bq⟩ := ih h2 (finite_twice ht)
    have tw : max q (2*p) ≠ ∞ :=
      (max_lt (lt_top_iff_ne_top.mpr tq) (lt_top_iff_ne_top.mpr (finite_twice ht))).ne
    refine ⟨_,hq.trans (le_max_left q _),tw,fun R => ?_⟩
    obtain ⟨M,hm⟩ := bq.increase (le_max_left _ _) tw R
    refine ⟨‖v.toContinuousLinearMap‖ * R * M,fun u hu hr => ?_⟩
    have hs := (mono (le_max_right _ _) (hu _ tw)).trans hr
    have ha := (lp_clm hu v.toContinuousLinearMap (finite_twice ht)).trans
      (mul_le_mul_of_nonneg_left hs (norm_nonneg _))
    exact (lp_smul (hu.linear v) (hu.poly h) ht).trans (mul_le_mul ha (hm u hu hr)
      lpNorm_nonneg (lpNorm_nonneg.trans ha))

end QINilpotent.PaperI.Scaling
