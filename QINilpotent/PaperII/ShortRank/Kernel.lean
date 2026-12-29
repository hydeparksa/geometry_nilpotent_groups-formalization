module

public import QINilpotent.PaperII.ShortSigned.Constant

/-! If one horizontal cofactor survives, the horizontal kernel is at most a line and lies in the centre. Projecting away any kernel vector proves the required adjugate fact. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Weak Admissible Fibres Stratified
open Forms
variable {G L V : Type*}
    [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [LocallyCompactSpace G] {B : G ≃ G}
    {J K : ℝ≥0} {A : G →* G} {F : G → G} {C : ℝ}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [SecondCountableTopology G] [FiniteDimensional ℝ V]
    {s W U : Set G} {a : ℝ}

theorem kernel_ray {A : L →L[ℝ] L} {v y : L} (n : adjugate A v ≠ 0) (h : A y = 0) :
    y ∈ ℝ ∙ adjugate A v := by
  by_cases z : y = 0
  · rw [z]
    exact Submodule.zero_mem _
  obtain ⟨p,hp⟩ := Module.Projective.exists_dual_eq_one ℝ z
  let T := ContinuousLinearMap.id ℝ L - p.toContinuousLinearMap.smulRight y
  have act (x : L) : T x = x - p x • y := rfl
  have k : T y = 0 := by rw [act,hp,one_smul,sub_self]
  have zero : T.det = 0 := LinearMap.det_eq_zero_iff_ker_ne_bot.mpr fun eq =>
    z (LinearMap.ker_eq_bot.mp eq (k.trans (map_zero T).symm))
  have eq : A.comp T = A := by
    ext x
    rw [ContinuousLinearMap.comp_apply,act,map_sub,map_smul,h,smul_zero,sub_zero]
  have v' : T (adjugate A v) = 0 :=
    calc
      _ = T (adjugate (A.comp T) v) := by rw [eq]
      _ = 0 := by rw [adjugate_comp,mul_adjugate,zero,zero_smul]
  rw [act,sub_eq_zero] at v'
  have nz : p (adjugate A v) ≠ 0 := fun b => n (by rw [v',b,zero_smul])
  exact Submodule.mem_span_singleton.mpr ⟨_,(inv_smul_eq_iff₀ nz).mpr v'⟩

def ThinKernel (e : ExpChart G L) (i : V →ₗ[ℝ] L) (P : V →ₗ[ℝ] V) :=
  ∃ v, ∀ y, P y = 0 → y ∈ ℝ ∙ v ∧ ∀ z, e.ad (i y) (i z) = 0

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [FiniteDimensional ℝ V] in
theorem thin_of_cofactor (l : LocallyLipschitz F) {x : G} (m : pansuAt D F x)
    {v : V} (n : H.cofactorField F v x ≠ 0) :
    ThinKernel e i (H.pansuBlock F x) := by
  let u := H.cofactorField F v x
  have nz : adjugate (pansu e D F x) (i v) ≠ 0 := by
    rw [← H.cofactor_incl l]
    exact fun h => n (H.injective (h.trans (map_zero i).symm))
  have ray (y : L) (hy : pansu e D F x y = 0) : y ∈ ℝ ∙ i u := by
    rw [show i u = _ from H.cofactor_incl l x v]
    exact kernel_ray nz hy
  refine ⟨u,fun y hy => ?_⟩
  have zero : pansu e D F x (i y) = 0 := by rw [← H.block_incl l,hy,map_zero]
  constructor
  · obtain ⟨b,eq⟩ := Submodule.mem_span_singleton.mp (ray _ zero)
    exact Submodule.mem_span_singleton.mpr ⟨b,H.injective ((map_smul i b u).trans eq)⟩
  intro z
  have r : pansu e D F x (e.ad (i y) (i z)) = 0 := by
    obtain ⟨B,h,b⟩ := m
    rw [h.pansu_eq b] at zero ⊢
    rw [ExpChart.logHom_ad H.smooth H.smooth,zero,map_zero]
    rfl
  obtain ⟨a,eq⟩ := Submodule.mem_span_singleton.mp (ray _ r)
  calc
    _ = H.layer 1 (e.ad (i y) (i z)) :=
      (H.layer_eq (mem_next_stratum y (mem_first_stratum _ _ z))).symm
    _ = 0 := by
      rw [← eq,map_smul,H.layer_zero (show 0 ≠ 1 by decide) (mem_first_stratum _ _ u),smul_zero]

end QINilpotent.PaperII.Short
