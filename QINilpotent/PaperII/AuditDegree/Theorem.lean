module

public import QINilpotent.PaperII.ShortProjection.Degree
public import QINilpotent.PaperII.Fibres.Integrals

/-! Paper II §16, short:degree. The projected map has degree of absolute
value one. Its signed Jacobian gives that multiple of Haar measure on
every relatively compact Borel set. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit
open Module Set NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Degree Short Weak Fibres Admissible Stratified

variable {G L V : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {D : Dilations G} [MeasurableSpace G] [BorelSpace G]

private theorem vanish {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {f : X → G} {r : X → ℝ} (m : Measurable f)
    (t : ∀ φ : Kernel e, Integrable (fun x => φ.val (f x) * r x) ν)
    (h : Vanishes e ν f r univ) {s : Set G} (b : MeasurableSet s) (k : IsCompact (closure s)) :
    (∫ x in f ⁻¹' s, r x ∂ν) = 0 := by
  let : MeasurableSpace L := borel L
  have : BorelSpace L := ⟨rfl⟩
  obtain ⟨φ,hφ⟩ := Fibres.plateau e isOpen_univ k (subset_univ _)
  have a : Annihilates ν (e.exp.symm ∘ f) (fun x => φ.val (f x) * r x) := by
    intro p hp
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) (h (timesTest hp φ))
    have z := timesTest_value hp φ (e.exp.symm (f x))
    simp only [value,e.exp.apply_symm_apply] at z
    rw [z,mul_assoc]
    rfl
  have u := a.set (e.exp.symm.measurable.comp m) (t φ) (b.preimage e.exp.measurable)
  rw [show (e.exp.symm ∘ f) ⁻¹' (e.exp ⁻¹' s) = f ⁻¹' s by ext x; simp] at u
  refine Eq.trans (integral_congr_ae ?_) u
  filter_upwards [ae_restrict_mem (b.preimage m)] with x hx
  rw [hφ _ (subset_closure hx),one_mul]

def SignedImage (μ : Measure G) (e : ExpChart G L) (D : Dilations G) (F : G → G)
    (a : ℝ) : Prop :=
  ∀ s : Set G, MeasurableSet s → IsCompact (closure s) →
    (∫ x in F ⁻¹' s, signed e D F x ∂μ) = a * μ.real s

section Volume
variable [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [IsTopologicalGroup G] [IsIsometricSMul G G] [LocallyCompactSpace G]
    [SecondCountableTopology G] {i : V →ₗ[ℝ] L} {c : ℕ} (H : Stratified e D i c)
    (μ : Measure G) [IsHaarMeasure μ] {F : G → G} {a : ℝ}
include H

theorem signed_image (hf : LocallyLipschitz F) (p : ProperGrowth F)
    (d : hasDegree μ e D F a) : SignedImage μ e D F a := by
  let f : G ⊕ G → G := Sum.elim F id
  let w : G ⊕ G → ℝ := Sum.elim (signed e D F) (fun _ => -a)
  have l : MeasurableEmbedding (@Sum.inl G G) :=
    ⟨Sum.inl_injective,measurable_inl,fun _ h => h.inl_image⟩
  have r : MeasurableEmbedding (@Sum.inr G G) :=
    ⟨Sum.inr_injective,measurable_inr,fun _ h => h.inr_image⟩
  let ν : Measure (G ⊕ G) := μ.map Sum.inl + μ.map Sum.inr
  have t (φ : Kernel e) : Integrable (fun x => φ.val (f x) * w x) ν := by
    have hc := (test_smooth φ).continuous
    rw [integrable_add_measure,l.integrable_map_iff,r.integrable_map_iff]
    refine ⟨?_,(hc.integrable_of_hasCompactSupport (μ := μ) (test_compact φ)).mul_const (-a)⟩
    have z := (signed_local H μ hf).continuous_mul (hc.comp hf.continuous)
    refine (z.integrableOn_isCompact (p.compact D hf.continuous (test_compact φ).isCompact)
      ).integrable_of_forall_notMem_eq_zero ?_
    intro x hx
    have eq : φ.val (F x) = 0 := not_ne_iff.mp fun h => hx (subset_tsupport _ h)
    simp [eq]
  have z : Vanishes e ν f w univ := by
    intro φ
    obtain ⟨u,v⟩ := integrable_add_measure.mp (t φ)
    rw [integral_add_measure u v,l.integral_map,r.integral_map]
    change signedIntegral μ e D F φ + (∫ x, φ.val x * -a ∂μ) = 0
    rw [d φ,integral_mul_const,mul_neg,mul_comm a,add_neg_cancel]
  intro s b k
  have v := vanish (hf.continuous.measurable.sumElim measurable_id) t z b k
  have u : IntegrableOn w (f ⁻¹' s) (μ.map Sum.inl) := by
    rw [l.integrableOn_map_iff]
    change IntegrableOn (signed e D F) (F ⁻¹' s) μ
    exact ((signed_local H μ hf).integrableOn_isCompact
      (p.compact D hf.continuous k)).mono_set (preimage_mono subset_closure)
  have y : IntegrableOn w (f ⁻¹' s) (μ.map Sum.inr) := by
    rw [r.integrableOn_map_iff]
    change IntegrableOn (fun _ => -a) s μ
    exact integrableOn_const (measure_mono subset_closure |>.trans_lt k.measure_lt_top).ne
  rw [restrict_add,integral_add_measure u y,l.setIntegral_map,r.setIntegral_map] at v
  change (∫ x in F ⁻¹' s, signed e D F x ∂μ) + (∫ _ in s, -a ∂μ) = 0 at v
  rwa [setIntegral_const,smul_eq_mul,mul_neg,mul_comm _ a,← sub_eq_add_neg,sub_eq_zero] at v

theorem full_degree {K J : ℝ≥0} {A : G →* G} {C : ℝ}
    (hf : LipschitzWith K F) (ha : LipschitzWith J A) (bij : Function.Bijective A)
    (close : ∀ x, ‖H.horizontal.p (F x) - H.horizontal.p (A x)‖ ≤ C) :
    ProperGrowth F ∧ ∃ a : ℝ, |a| = 1 ∧ hasDegree μ e D F a ∧ SignedImage μ e D F a := by
  let d := (e.logHom e A ha.continuous).det
  have n : d ≠ 0 := det_ne e ha.continuous bij
  have g := growth H hf ha bij.1 close
  have h : hasDegree μ e D F (d / |d|) := fun η =>
    (signed_infinity H μ hf ha bij.1 close η).trans (degree_linear H μ ha bij η)
  exact ⟨g,_,by rw [abs_div,abs_abs,div_self (abs_ne_zero.mpr n)],h,
    signed_image H μ hf.locallyLipschitz g h⟩

end Volume

open Variation MatrixGroup Orbit RowCriterion
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [IsTopologicalGroup G] [IsIsometricSMul G G] [LocallyCompactSpace G]
    [SecondCountableTopology G] {i : V →ₗ[ℝ] L} {c : ℕ} {H : Stratified e D i c}
    {B : G ≃ G} {K : ℝ≥0} {a : V ≃ₗ[ℝ] V} {U : G ≃* G}
    {E : Submodule ℝ V} {π : G →* H.horizontal.H E}

theorem projected_degree (r : Retracts H E π) (g : G) (b : TwoBound H B)
    (u : extendsBlock H.horizontal a U) (p : push (operator a) E = E)
    (hf : LipschitzWith K (rotated H E B g U)) :
    let F := π ∘ rotated H E B g U
    let D' := (H.leaf_invariant E).restrict
    (∃ k, LipschitzWith k F) ∧ ProperGrowth F ∧ ∃ s : ℝ, |s| = 1 ∧
      hasDegree haar (H.leafChart E) D' F s ∧ SignedImage haar (H.leafChart E) D' F s := by
  obtain ⟨_,q⟩ := RowCriterion.lip (H.leaf E) H r
  obtain ⟨_,l⟩ := RowCriterion.lip H H (π := U.toMonoidHom) (A := a.toLinearMap)
    ⟨u.1.cont,u.2⟩
  let A := π.comp (U.toMonoidHom.comp (H.horizontal.H E).subtype)
  have incl : LipschitzWith 1 (H.horizontal.H E).subtype :=
    (show Isometry (H.horizontal.H E).subtype from fun _ _ => rfl).lipschitzWith
  obtain ⟨C,c⟩ := r.close g b u
  exact ⟨⟨_,q.comp hf⟩,full_degree (H.leaf E) haar (q.comp hf)
    (A := A) (q.comp (l.comp incl)) (r.bijective u p) c⟩

end QINilpotent.PaperII.Audit
