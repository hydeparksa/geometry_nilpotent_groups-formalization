module

public import QINilpotent.PaperI.EstimateFR.Adjoint

/-! Spatial differentiation of a Schwartz-valued time family with a
jointly smooth function on an open set. No topology in the time variable
on the space of slices is imposed. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff SchwartzMap

namespace Heat
open Operator
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [FiniteDimensional ℝ L] [IsTopologicalGroup G] {c : ℕ}
    (C : CentralFiltration e c) {ι : Type*} (X : ι → L)

def future (L : Type*) : Set (L × ℝ) := {p | 0 < p.2}

omit [FiniteDimensional ℝ L] [NormedSpace ℝ L] in
theorem future_open : IsOpen (future L) := isOpen_lt continuous_const continuous_snd

noncomputable def joint (s : ℝ → 𝓢(L, ℝ)) (p : L × ℝ) := s p.2 p.1

noncomputable def spatial (P : Operator ι) (s : ℝ → 𝓢(L, ℝ)) :=
  joint (fun t => onS C X P (s t))

noncomputable def time (f : L × ℝ → ℝ) (p : L × ℝ) := fderiv ℝ f p (0,1)

variable {s : ℝ → 𝓢(L, ℝ)} {U : Set (L × ℝ)}

theorem joint_left_eq (v : L) {p : L × ℝ} (h : DifferentiableAt ℝ (joint s) p) :
    leftS C v (s p.2) p.1 = fderiv ℝ (joint s) p (e.psi p.1 v,0) := by
  let T := ContinuousLinearMap.inl ℝ L ℝ
  have ds : HasFDerivAt (fun x => (x,p.2)) T p.1 :=
    (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
  have d : HasFDerivAt (s p.2) ((fderiv ℝ (joint s) p).comp T) p.1 :=
    HasFDerivAt.comp (g := joint s) (f := fun x => (x,p.2)) p.1 h.hasFDerivAt ds
  rw [leftS_apply,d.fderiv]
  rfl

theorem spatial_smooth (P : Operator ι) (hU : IsOpen U)
    (hs : ContDiffOn ℝ ∞ (joint s) U) : ContDiffOn ℝ ∞ (spatial C X P s) U := by
  induction P using FreeAlgebra.induction generalizing s with
  | grade0 t =>
    unfold spatial
    rw [AlgHom.commutes,Algebra.algebraMap_eq_smul_one]
    exact contDiffOn_const.smul hs
  | grade1 i =>
    unfold spatial
    rw [onS_letter]
    have hψ : ContDiff ℝ ∞ (fun p : L × ℝ => (e.psi p.1 (X i),(0:ℝ))) :=
      ((ChartPolynomial.psi C (X i)).smooth.comp contDiff_fst).prodMk contDiff_const
    refine ((hs.fderiv_of_isOpen hU (by simp : ∞ + 1 ≤ (∞ : ℕ∞ω))).clm_apply
      hψ.contDiffOn).congr ?_
    intro p hp
    exact joint_left_eq C _
      ((hs.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hp))
  | mul P Q ih jh =>
    unfold spatial
    rw [map_mul]
    exact ih (jh hs)
  | add P Q ih jh =>
    unfold spatial
    rw [map_add]
    exact (ih hs).add (jh hs)

theorem spatial_support (P : Operator ι) : tsupport (spatial C X P s) ⊆ tsupport (joint s) := by
  induction P using FreeAlgebra.induction generalizing s with
  | grade0 t =>
    unfold spatial
    rw [AlgHom.commutes,Algebra.algebraMap_eq_smul_one]
    exact tsupport_smul_subset_right (fun _ => t) (joint s)
  | grade1 i =>
    unfold spatial
    rw [onS_letter]
    apply closure_minimal _ (isClosed_tsupport _)
    intro p hp
    by_contra ht
    have eq := notMem_tsupport_iff_eventuallyEq.mp ht
    have e' : (s p.2 : L → ℝ) =ᶠ[𝓝 p.1] fun _ => 0 :=
      eq.comp_tendsto ((Continuous.prodMk_left p.2).tendsto p.1)
    apply hp
    change leftS C _ _ _ = _
    rw [leftS_apply,e'.fderiv_eq,fderiv_const_apply,zero_apply]
  | mul P Q ih jh =>
    unfold spatial
    rw [map_mul]
    exact (ih (s := fun t => onS C X Q (s t))).trans jh
  | add P Q ih jh =>
    unfold spatial
    rw [map_add]
    exact (tsupport_add (spatial C X P s) (spatial C X Q s)).trans (union_subset ih jh)

end Heat

end QINilpotent.PaperI.Estimates
