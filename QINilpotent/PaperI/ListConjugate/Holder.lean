module

public import QINilpotent.PaperI.ListInside.Mix

/-! At a conjugate exponent the same estimates follow by duality. We work on moment vectors and use an explicit norming vector. -/
@[expose] public section
namespace QINilpotent.PaperI.Transfer
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Measure PaperII
open scoped CompactlySupported

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ} {x y z : Hilbert μ} {u v : ℤ → Hilbert μ} {s : Finset ℤ}
    {p q : ℝ≥0∞} {C : ℝ} (h : p.toReal.HolderConjugate q.toReal)

include h

theorem conjugate_bound (m : HasMoments μ X) (n : HasMoments μ Y)
    (a : ∀ ω, 0 ≤ X ω) (b : ∀ ω, 0 ≤ Y ω) :
    (∫ ω, X ω * Y ω ∂μ) ≤ lpNorm X p μ * lpNorm Y q μ := by
  have E := integral_mul_le_Lp_mul_Lq_of_nonneg h (Eventually.of_forall a : 0 ≤ᵐ[μ] X)
    (Eventually.of_forall b : 0 ≤ᵐ[μ] Y) (m _ ENNReal.ofReal_ne_top) (n _ ENNReal.ofReal_ne_top)
  rw [← lp_to_integral m a h.pos,← lp_to_integral n b h.symm.pos,one_div,one_div,
    Real.rpow_rpow_inv lpNorm_nonneg h.ne_zero,
    Real.rpow_rpow_inv lpNorm_nonneg h.symm.ne_zero] at E
  exact E

theorem inner_holder [IsProbabilityMeasure μ] (a : HasMoments μ (x : Ω → ℝ))
    (b : HasMoments μ (y : Ω → ℝ)) :
    ⟪x,y⟫ ≤ lpNorm x p μ * lpNorm y q μ := by
  have E := conjugate_bound h a.abs b.abs (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)
  rw [show lpNorm (fun ω => |x ω|) p μ = lpNorm x p μ from lpNorm_abs a.meas _,
    show lpNorm (fun ω => |y ω|) q μ = lpNorm y q μ from lpNorm_abs b.meas _] at E
  rw [real_inner_comm,L2.inner_def]
  apply le_trans _ E
  apply integral_mono (L2.integrable_inner y x) (a.abs.mul b.abs).integrable
  intro ω
  change x ω * y ω ≤ |x ω| * |y ω|
  rw [← abs_mul]
  exact le_abs_self _

theorem norming_exponent (m : HasMoments μ X) (a : ∀ ω, 0 ≤ X ω) :
    lpNorm (fun ω => X ω ^ (q.toReal - 1)) p μ = lpNorm X q μ ^ (q.toReal-1) := by
  have z := m.rpow h.symm.sub_one_pos a
  have e := lp_to_integral z (fun _ => Real.rpow_nonneg (a _) _) h.pos
  simp only [← Real.rpow_mul (a _),h.symm.sub_one_mul_conj] at e
  rw [← lp_to_integral m a h.symm.pos] at e
  rw [← Real.rpow_rpow_inv lpNorm_nonneg h.ne_zero,e,← Real.rpow_mul lpNorm_nonneg,
    ← div_eq_mul_inv,h.symm.div_conj_eq_sub_one]

theorem test_positive (m : HasMoments μ X) (a : ∀ ω, 0 ≤ X ω) (hc : 0 ≤ C)
    (b : ∀ z : Hilbert μ, 0 ≤ z → HasMoments μ (z : Ω → ℝ) →
      (∫ ω, X ω * z ω ∂μ) ≤ C * lpNorm z p μ) :
    lpNorm X q μ ≤ C := by
  have z := m.rpow h.symm.sub_one_pos a
  have e := b _ (asVector_pos z (fun _ => Real.rpow_nonneg (a _) _)) (asVector_all _)
  have d : (∫ ω, X ω * asVector z ω ∂μ) = lpNorm X q μ ^ q.toReal := by
    rw [lp_to_integral m a h.symm.pos]
    refine integral_congr_ae ?_
    filter_upwards [asVector_ae z] with ω ho
    simp only [ho]
    conv_lhs => lhs; rw [← Real.rpow_one (X ω)]
    rw [← Real.rpow_add' (a ω)
      (by linarith [h.symm.pos] : (1:ℝ)+(q.toReal-1) ≠ 0),add_sub_cancel]
  rw [d,lp_ae _ (asVector_ae z),norming_exponent h m a] at e
  rcases (lpNorm_nonneg (f := X) (p := q) (μ := μ)).eq_or_lt with hz|hz
  · exact hz.ge.trans hc
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hz (q.toReal-1))
  refine le_trans (le_of_eq ?_) e
  conv_lhs => lhs; rw [← Real.rpow_one (lpNorm X q μ)]
  rw [← Real.rpow_add hz,add_sub_cancel]

end QINilpotent.PaperI.Transfer
