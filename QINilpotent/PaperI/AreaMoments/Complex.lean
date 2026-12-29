module

public import QINilpotent.PaperI.AreaMoments.Remove

/-! Removing real and imaginary parts of finitely many complex moments. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

open Estimates Transfer PaperII.Weak Measure

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {d u : ℝ} {w v : Family e μ}
variable {T : Submodule ℝ (Kernel e)} {K : Set L} {φ : Kernel e}

def ControlledComplex (l : Kernel e →ₗ[ℝ] ℂ) :=
  ∀ K : Set L, IsCompact K → ∃ C : ℝ, 0 ≤ C ∧
    ∀ φ : Kernel e, Supported K φ → SmallTest 0 1 φ → ‖l φ‖ ≤ C

theorem UniformTests.complex {l : Kernel e →ₗ[ℝ] ℂ} (h : UniformTests (T ⊓ LinearMap.ker l) w)
    (hl : ControlledComplex l) (fixed : ∀ ψ ∈ T, Squares (fun n => w n ψ)) : UniformTests T w := by
  let r := Complex.reCLM.toLinearMap.comp l
  let i := Complex.imCLM.toLinearMap.comp l
  have hr : ControlledMoment r := by
    intro K hK
    obtain ⟨C,hC,b⟩ := hl K hK
    exact ⟨C,hC,fun φ hs ha => (Complex.abs_re_le_norm _).trans (b φ hs ha)⟩
  have hi : ControlledMoment i := by
    intro K hK
    obtain ⟨C,hC,b⟩ := hl K hK
    exact ⟨C,hC,fun φ hs ha => (Complex.abs_im_le_norm _).trans (b φ hs ha)⟩
  have he : T ⊓ LinearMap.ker l = (T ⊓ LinearMap.ker r) ⊓ LinearMap.ker i := by
    ext φ
    rw [Submodule.mem_inf,Submodule.mem_inf,Submodule.mem_inf,
      LinearMap.mem_ker,LinearMap.mem_ker,LinearMap.mem_ker,Complex.ext_iff,and_assoc]
    rfl
  rw [he] at h
  exact (h.remove hi (fun ψ hψ => fixed ψ hψ.1)).remove hr fixed

theorem UniformTests.finite {ι : Type*} (l : ι → Kernel e →ₗ[ℝ] ℂ) (s : Finset ι)
    (h : UniformTests (T ⊓ ⨅ j ∈ s, LinearMap.ker (l j)) w)
    (hl : ∀ j, ControlledComplex (l j))
    (fixed : ∀ ψ ∈ T, Squares (fun n => w n ψ)) : UniformTests T w := by
  classical
  induction s using Finset.induction_on generalizing T with
  | empty => simpa using h
  | insert j s _ ih =>
    rw [Finset.iInf_insert,← inf_assoc] at h
    exact (ih h (fun ψ hψ => fixed ψ hψ.1)).complex (hl j) fixed

variable [MeasurableSpace L] [BorelSpace L] {ν : Measure L} [IsAddHaarMeasure ν]

theorem density_control {p : L → ℂ} (hp : Continuous p) :
    ControlledComplex (density (e := e) (Ω := univ) ν hp) := by
  intro K hK
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hp.continuousOn
  refine ⟨|C| * ν.real K,by positivity,fun φ hs ha => ?_⟩
  change ‖∫ x, value φ x • p x ∂ν‖ ≤ _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) (fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport (fun m => hx (hs m)),zero_smul])]
  refine norm_setIntegral_le_of_norm_le_const hK.measure_lt_top fun x hx => ?_
  rw [norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (ha.bound x)).trans
    ((hC x hx).trans (le_abs_self _))

end QINilpotent.PaperI.Areas
