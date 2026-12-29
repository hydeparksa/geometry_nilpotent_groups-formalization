module

public import QINilpotent.PaperI.TransportMotion.Orbit

/-! The product rule at a zero of one factor only needs fourth-moment continuity of the other. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Measure Areas

variable {Ω U : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [AddCommGroup U] [Module ℝ U] {x y z : Values U (Hilbert μ)}
    {B C : U →ₗ[ℝ] Dual ℝ U} {l m : Dual ℝ U}
variable [IsProbabilityMeasure μ]

noncomputable def Well.four (h : Well x) : Dual ℝ U →ₗ[ℝ] Fourth μ where
  toFun l := fourth (x l)
  map_add' l m := by
    apply embed_injective
    rw [map_add embed,embed_fourth (h l).all,embed_fourth (h m).all,embed_fourth (h _).all,map_add]
  map_smul' t l := by
    apply embed_injective
    rw [map_smul embed,embed_fourth (h l).all,embed_fourth (h _).all,map_smul]
    rfl

theorem fourth_zero : fourth (0 : Hilbert μ) = 0 := by
  apply embed_injective
  rw [map_zero,embed_fourth Good.zero.all]

omit [IsProbabilityMeasure μ] in
theorem times_derivative {a b : ℝ → Fourth μ} {c : Fourth μ}
    (da : HasDerivAt a c 0) (zero : a 0 = 0) (cb : Continuous b) :
    HasDerivAt (fun t => times (a t) (b t)) (times c (b 0)) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at da ⊢
  simp only [zero_add,zero,sub_zero,map_zero,show (0 : Fourth μ →L[ℝ] Hilbert μ) (b 0) = 0 from rfl] at da ⊢
  have hc : Continuous (fun p : Fourth μ × Fourth μ => times p.1 p.2) :=
    (times.continuous.comp continuous_fst).clm_apply continuous_snd
  have h := (hc.tendsto (c,b 0)).comp (da.prodMk_nhds ((cb.tendsto 0).mono_left nhdsWithin_le_nhds))
  simpa only [Function.comp_def,map_smul] using! h

def Varies4 (f : ℝ → Values U (Hilbert μ)) : Prop :=
  ∀ l, Continuous (fun t => fourth (f t l))

variable [FiniteDimensional ℝ U]

theorem Varies4.eval {f : ℝ → Values U (Hilbert μ)}
    (h : Varies4 f) (w : ∀ s, Well (f s)) {l : ℝ → Dual ℝ U}
    (hl : ∀ z : Dual ℝ (Dual ℝ U), Continuous (fun t => z (l t))) :
    Continuous (fun t => fourth (f t (l t))) :=
  Parallel.continuous_pair (T := fun t => (w t).four) h hl

theorem bi_derivative {f g : ℝ → Values U (Hilbert μ)} {b : ℝ → U →ₗ[ℝ] Dual ℝ U}
    (da : ∀ l, HasDerivAt (fun t => fourth (f t l)) (fourth (x l)) 0)
    (zero : f 0 = 0) (wg : ∀ t, Well (g t)) (hg : Varies4 g)
    (hb : ∀ p : U, ∀ z : Dual ℝ (Dual ℝ U), Continuous (fun t => z (b t p))) :
    HasDerivAt (fun t => bi (b t) (f t) (g t)) (bi (b 0) x (g 0)) 0 := by
  unfold bi product
  refine HasDerivAt.fun_sum fun i _ => times_derivative (da _) ?_ (hg.eval wg (hb _))
  rw [zero,LinearMap.zero_apply,fourth_zero]

end QINilpotent.PaperI.Transport
