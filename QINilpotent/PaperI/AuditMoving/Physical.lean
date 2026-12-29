module

public import QINilpotent.PaperI.AuditMoving.Tests
public import QINilpotent.PaperI.AuditMoving.Density

/-! The moving law of §18 is defined directly on the source, using the ordinary dilations and any smooth probability density in the chosen coordinates. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

open PaperII Scaling Geometry Metric Measure
open scoped NNReal ContDiff

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {c : ℕ} {C : CentralFiltration e c} (P : Split C)

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} {D : CentralFiltration d m} (Q : Split D)


variable {P Q} (Φ : Identification P Q)
attribute [local instance] gradedMetric graded_left

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω]
    [SecondCountableTopology Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (T : Hull.Motion G Ω)
    [MeasurableSpace L] [BorelSpace L] (η : Measure L) [IsAddHaarMeasure η]
    (φ : L → ℝ) {R : ℕ → ℝ} {ξ : ℕ → Ω} {μ : ProbabilityMeasure Ω}

def ScaledLimit (P : Split C) (R : ℕ → ℝ) (ξ : ℕ → Ω) (μ : ProbabilityMeasure Ω) :=
  ∀ f : C(Ω,ℝ), Tendsto (fun j => ∫ y, φ y * f (T.act (e.exp (P.dil (R j) y)) (ξ j)) ∂η)
    atTop (𝓝 (∫ x, f x ∂(μ : Measure Ω)))

variable {φ T η} {n : ℕ} (W : Free.Model (letters Q) n) (hc : c ≤ n)
    [MeasurableSpace W.G] [BorelSpace W.G]
    (sm : ContDiff ℝ ∞ φ) (co : HasCompactSupport φ) (mass : (∫ y, φ y ∂η) = 1)
    (hr : Tendsto R atTop atTop) (pos : ∀ i, 0 < R i)

include sm co mass hr pos
omit [T2Space Ω] [SecondCountableTopology Ω] [BorelSpace Ω] in
theorem ScaledLimit.transfer (h : ScaledLimit T η φ P R ξ μ) :
    ∃ (ν : Measure W.G) (χ : Kernel W.e),
      IsHaarMeasure ν ∧ IsInvInvariant ν ∧ IsMulRightInvariant ν ∧
        (∫ x, χ.val x ∂ν) = 1 ∧ TestLimit W ν T (sourceMap Φ W hc) χ R ξ μ := by
  let _ := borel W.L
  have : BorelSpace W.L := ⟨rfl⟩
  obtain ⟨ρ₁,ψ,hρ,b,k,q⟩ := Perturbation.density η (projectZero_onto Φ W hc) sm co
  let χ : Kernel W.e := ofChart ψ b k (by simp)
  have he (x : W.L) : χ.val (W.e.exp x) = ψ x := value_ofChart b k _ _
  let ν := ρ₁.map W.e.exp
  have : IsHaarMeasure ν := haar_exp W.e W.D W.H.smooth ρ₁
  refine ⟨ν,χ,this,haar_inv W.e W.D ν W.H.smooth,haar_right W.e W.D ν W.H.smooth,?_,?_⟩
  · unfold ν
    rw [integral_map W.e.exp.measurable.aemeasurable (test_cont χ).aestronglyMeasurable]
    simpa only [he,mul_one,mass] using q (fun _ => 1) continuous_const
  intro f
  let F (i : ℕ) (x : L) := f (T.act (e.exp (P.dil (R i) x)) (ξ i))
  have cf (i : ℕ) : Continuous (F i) :=
    f.continuous.comp ((T.orbit _).comp
      (e.exp.continuous.comp (P.dil _).continuous_of_finiteDimensional))
  obtain ⟨A,hA⟩ := isCompact_univ.exists_bound_of_continuousOn f.continuous.continuousOn
  have z := Perturbation.quotient_transfer ρ₁ b.continuous k (projectZero_onto Φ W hc)
    (projectAt_tends Φ W hc hr) cf (M := A) (fun _ _ => hA _ (mem_univ _))
  have eq (i : ℕ) :
      test ν χ (fun y => f (T.act (sourceMap Φ W hc (W.D.δ (R i) y)) (ξ i))) =
        ∫ y, ψ y * F i (projectAt Φ W hc (R i) y) ∂ρ₁ := by
    have d : Continuous (fun y => χ.val y * f (T.act (sourceMap Φ W hc (W.D.δ (R i) y)) (ξ i))) :=
      (test_cont χ).mul (f.continuous.comp ((T.orbit _).comp
        ((source_cont Φ W hc).comp (W.D.continuous (pos _)))))
    unfold test ν
    rw [integral_map W.e.exp.measurable.aemeasurable d.aestronglyMeasurable]
    simp only [he,F,projectAt_eq Φ W hc (pos _)]
  simp_rw [eq]
  simp_rw [q _ (cf _)] at z
  have t := z.add (h f)
  rw [zero_add] at t
  simpa only [F,sub_add_cancel] using t

end QINilpotent.PaperI.Moving
