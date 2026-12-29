module

public import QINilpotent.PaperI.EstimateEnergy.TimeTest
public import QINilpotent.PaperI.EstimateEnergy.LocalBound
public import QINilpotent.PaperII.Sobolev.Generator

/-!
# The regular action on real L²

A right translation differentiates to the left invariant field. A Bochner
average for the dilated representation agrees almost everywhere with the
ordinary scalar average. The identification uses compact test pairings.
-/
@[expose] public section
namespace QINilpotent.PaperI.Estimates.Heat.Energy
open Set MeasureTheory Measure PaperII PaperII.Weak Cuts Sobolev
open scoped RealInnerProductSpace

universe u

variable {G L : Type u} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [IsHaarMeasure μ] [IsMulRightInvariant μ]
    [SecondCountableTopology G] [LocallyCompactSpace G]

/-- Right translations on L², in the notation of Paper I. -/
noncomputable def regularAction : Action G (Square μ) where
  T := (right μ).act
  iso g u v := (translate μ g).inner_map_map u v

theorem regular_strong : (regularAction μ).Strong := (right μ).cont

variable [FiniteDimensional ℝ L]

theorem regular_generator (law : smoothLaw e) (f : Kernel e) (v : L) :
    (regularAction μ).HasD e v (test μ f) (test μ (testField law univ v f)) := by
  apply (weak_iff_generator μ law v _ _).mp
  rw [weak_iff]
  intro φ
  have eq := LinearMap.congr_fun (regular_derivative μ law v
    (f := ⟨f.val,test_cont f⟩)
    (g := ⟨field e v f.val,(Weak.test_smooth f |>.field law v).continuous⟩)
    (fun z t => field_line law (Weak.test_smooth f) z v t)) φ
  rw [weakField_apply,regular_apply,regular_apply,← Complex.ofReal_neg,Complex.ofReal_inj] at eq
  refine Eq.trans ?_ (eq.symm.trans ?_)
  · exact integral_congr_ae ((test_ae μ (testField law univ v f)).mono fun z hz =>
      congrArg (φ.val z * ·) hz)
  · exact congrArg Neg.neg (integral_congr_ae ((test_ae μ f).symm.mono fun z hz =>
      congrArg (field e v φ.val z * ·) hz))

variable (A : GradedScale e) (t : ℝ) (φ : Kernel e)

/-- Average a scalar function along the right translates determined by
the scaled kernel. -/
noncomputable def scalarAverage (f : G → ℝ) (z : G) : ℝ :=
  ∫ g, φ.val g * f (z * A.hom t g) ∂μ

omit [IsMulRightInvariant μ] [SecondCountableTopology G] [FiniteDimensional ℝ L] in
theorem scalar_continuous {f : G → ℝ} (hf : Continuous f) :
    Continuous (scalarAverage μ A t φ f) := by
  let F (z g : G) := φ.val g * f (z * A.hom t g)
  have hc : Continuous (Function.uncurry F) :=
    ((test_cont φ).comp continuous_snd).mul
      (hf.comp (continuous_fst.mul ((A.hom_continuous t).comp continuous_snd)))
  have eq (z : G) : scalarAverage μ A t φ f z = ∫ g in tsupport φ.val, F z g ∂μ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun g hg => by simp [image_eq_zero_of_notMem_tsupport hg])).symm
  unfold scalarAverage at *
  simp_rw [eq]
  exact continuous_parametric_integral_of_continuous hc (test_compact φ)

theorem scalar_average_ae (f : Kernel e) :
    ((scaledAction (regular_strong μ) A t).average μ φ (test μ f) : G → ℝ) =ᵐ[μ]
      scalarAverage μ A t φ f.val := by
  apply test_pairings_ext (e := e) ((Lp.memLp _).locallyIntegrable (by norm_num))
    (scalar_continuous μ A t φ (test_cont f)).locallyIntegrable
  intro ψ
  rw [← inner_test,OrthogonalAction.inner_avg]
  let F (g z : G) := φ.val g * (ψ.val z * f.val (z * A.hom t g))
  have hi : Integrable (Function.uncurry F) (μ.prod μ) := by
    have hc : Continuous (Function.uncurry F) :=
      ((test_cont φ).comp continuous_fst).mul (((test_cont ψ).comp continuous_snd).mul
        ((test_cont f).comp (continuous_snd.mul ((A.hom_continuous t).comp continuous_fst))))
    apply hc.integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact ((test_compact φ).prod (test_compact ψ))
    rintro ⟨g,z⟩ hx
    change φ.val g * (ψ.val z * f.val (z * A.hom t g)) ≠ 0 at hx
    exact ⟨subset_tsupport _ (fun h => hx (by simp [h])),
      subset_tsupport _ (fun h => hx (by simp [h]))⟩
  refine Eq.trans ?_ ((integral_integral_swap (f := F) hi).trans ?_)
  · refine integral_congr_ae (ae_of_all _ fun g => ?_)
    dsimp only [F]
    rw [inner_test,integral_const_mul]
    apply congrArg (φ.val g * ·)
    have h := (right_ae μ (A.hom t g) (test μ f)).trans
      ((measurePreserving_mul_right μ _).quasiMeasurePreserving.ae_eq_comp (test_ae μ f))
    exact integral_congr_ae (h.mono fun z hz => congrArg (ψ.val z * ·) hz)
  · refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only [F,scalarAverage]
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun g => mul_left_comm _ _ _)

/-- The L² norm of a real function. We use this only for functions
identified almost everywhere with an element of L². -/
noncomputable def realL2 (μ : Measure G) (f : G → ℝ) : ℝ :=
  √(∫ z, (f z)^2 ∂μ)

omit [Group G] [MetricSpace G] [IsTopologicalGroup G] [BorelSpace G] [IsHaarMeasure μ] [IsMulRightInvariant μ]
    [SecondCountableTopology G] [LocallyCompactSpace G] in
theorem realL2_ae {f : G → ℝ} {w : Square μ} (h : (w : G → ℝ) =ᵐ[μ] f) :
    realL2 μ f = ‖w‖ := by
  have eq : ‖w‖^2 = ∫ z, (f z)^2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [h] with z hz
    rw [Real.inner_apply,hz,sq]
  rw [realL2,← eq,Real.sqrt_sq (norm_nonneg w)]

theorem norm_average_error (f : Kernel e) :
    realL2 μ (fun z => f.val z - scalarAverage μ A t φ f.val z) =
      ‖test μ f - (scaledAction (regular_strong μ) A t).average μ φ (test μ f)‖ :=
  realL2_ae μ ((Lp.coeFn_sub _ _).trans ((test_ae μ f).sub (scalar_average_ae μ A t φ f)))

end QINilpotent.PaperI.Estimates.Heat.Energy
