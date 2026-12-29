module

public import QINilpotent.PaperI.ListInside.Expansion

/-! Cutting off the Lipschitz factors on a common compact set. -/
@[expose] public section
namespace QINilpotent.PaperI.Transfer
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Measure PaperII
open scoped CompactlySupported

open Estimates

variable {G : Type*} [Group G] [MetricSpace G]
    {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {σ : DyadicLaw G} {φ : Kernel e}
variable {K : Set L} {A B : ℝ} {m : ℕ}
variable [FiniteDimensional ℝ L] {P : Parameter} {R N M : ℝ} {k f : C_c(G, ℝ)}

theorem cutoff (e : ExpChart G L) (hK : IsCompact K) : ∃ R : ℝ, ∃ k : C_c(G, ℝ),
    Regular e R 1 k ∧ ∀ x ∈ K, k (e.exp x) = 1 := by
  obtain ⟨B,h⟩ := hK.exists_bound_of_continuousOn (continuous_id' (X := L)).continuousOn
  let r := fun g => max (B+1 - max ‖e.exp.symm g‖ B) 0
  have ct : Continuous r := by unfold r; fun_prop
  have out (g : G) (hg : g ∉ disc e (B+1)) : r g = 0 := by
    have le := le_of_not_ge (mt mem_disc.mpr hg)
    exact max_eq_right (sub_nonpos.mpr (le.trans (le_max_left _ _)))
  have sc := HasCompactSupport.of_support_subset_isCompact (f := r) (compact_disc e (B+1))
    (fun g hg => by_contra fun ng => hg (out g ng))
  let k : C_c(G, ℝ) := ⟨⟨r,ct⟩,sc⟩
  refine ⟨B+1,k,⟨out,fun g => ?_,fun g u => ?_⟩,fun x hx => ?_⟩
  · change |r g| ≤ _
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [le_max_right ‖e.exp.symm g‖ B]) zero_le_one
  · change |r g - r u| ≤ _
    apply (abs_max_sub_max_le_abs _ _ _).trans
    rw [sub_sub_sub_cancel_left,abs_sub_comm,one_mul]
    exact (abs_max_sub_max_le_abs _ _ _).trans (abs_norm_sub_norm_le _ _)
  change r (e.exp x) = 1
  simp only [r,e.exp.symm_apply_apply,max_eq_right (h x hx),add_sub_cancel_left,
    max_eq_left zero_le_one]

omit [FiniteDimensional ℝ L] in
theorem Regular.minus (h : Regular e R N f) (j : Regular e R M k) :
    Regular e R (N+M) (f-k) where
  outside g hg := by change f g - k g = 0; rw [h.outside _ hg,j.outside _ hg,sub_zero]
  finite g := (abs_sub _ _).trans (add_le_add (h.finite g) (j.finite g))
  lip g u := by
    change |f g - k g - (f u - k u)| ≤ _
    rw [sub_sub_sub_comm,add_mul]
    exact (abs_sub _ _).trans (add_le_add (h.lip g u) (j.lip g u))

namespace Factors

noncomputable def cut (f : Factors P L) (e : ExpChart G L) (k : C_c(G, ℝ))
    (t : P.T) : C_c(G, ℝ) :=
  ⟨⟨fun g => k g * f.F t (e.exp.symm g),
    k.continuous.mul (f.cont.comp (continuous_const.prodMk e.exp.symm.continuous))⟩,
    k.hasCompactSupport'.mul_right⟩

omit [FiniteDimensional ℝ L] in
theorem cut_val (f : Factors P L) (e : ExpChart G L) (k : C_c(G, ℝ)) (t : P.T) (g : G) :
    f.cut e k t g = k g * f.F t (e.exp.symm g) := rfl

omit [FiniteDimensional ℝ L] in
theorem cut_regular (f : Factors P L) (h : Regular e R 1 k) (t : P.T) :
    Regular e R (1*f.C+1*f.C) (f.cut e k t) where
  outside g hg := by rw [cut_val,h.outside g hg,zero_mul]
  finite g := by
    rw [cut_val,abs_mul]
    exact (mul_le_mul (h.finite _) (f.bound _ _) (abs_nonneg _) zero_le_one).trans
      (le_add_of_nonneg_right (mul_nonneg zero_le_one f.pos))
  lip g u := bounded_product (h.finite _) (f.bound _ _) (h.lip _ _) (f.lip _ _ _)

omit [FiniteDimensional ℝ L] in
theorem cut_cont (f : Factors P L) (e : ExpChart G L) (k : C_c(G, ℝ)) :
    Continuous (fun p : P.T × G => f.cut e k p.1 p.2) :=
  (k.continuous.comp continuous_snd).mul
    (f.cont.comp (continuous_fst.prodMk (e.exp.symm.continuous.comp continuous_snd)))

end Factors

end QINilpotent.PaperI.Transfer
