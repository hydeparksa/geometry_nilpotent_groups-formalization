module

public import QINilpotent.PaperI.NetBases.Uniform

/-! For any fixed base, deterministic rebasing agrees almost surely with shifting the original map on the whole group. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {Ω A T Y : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T] {a : ExpChart A T}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ} (P : CentralFiltration a n)
    {p : Ω → A → Y} [FiniteDimensional ℝ Y]
    {G L V : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {u : G →* A} (hu : Continuous u) (π : Y →ₗ[ℝ] V)
variable [IsTopologicalGroup G] [IsIsometricSMul G G] [FiniteDimensional ℝ V]
    {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ} (H : Stratified e D i c)
variable {R M : Type*} [Group R] [TopologicalSpace R] [IsTopologicalGroup R]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart R M} {m : ℕ} (Q : CentralFiltration d m)
    [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Cocycle μ A d} {p₀ : M →ₗ[ℝ] Y} (kill : ∀ x y, p₀ (d.ad x y) = 0)

noncomputable def ordinary (F : Cocycle μ A d) (p₀ : M →ₗ[ℝ] Y) (ω : Ω) (b : A) :=
  p₀ (F.b b ω)

include H hu
omit [IsTopologicalGroup A] [FiniteDimensional ℝ T] [FiniteDimensional ℝ Y]

omit [IsTopologicalGroup R] [FiniteDimensional ℝ M] in
theorem UniformFirst.shifted_lip (h : UniformFirst a (ordinary F p₀)) :
    ∃ B, ∀ ω, LipschitzWith B (fun g => p₀ (F.b (u g) ω)) := by
  obtain ⟨B,hB⟩ := h.moved_lip hu H
  refine ⟨B,fun ω => ?_⟩
  have he : moved (ordinary F p₀) u ω 1 = fun g => p₀ (F.b (u g) ω) := by
    funext g
    rw [moved,one_mul,h.one,sub_zero]
    rfl
  rw [← he]
  exact hB ω 1

include Q kill in
theorem UniformFirst.moved_ae (h : UniformFirst a (ordinary F p₀)) (b : A) :
    ∀ᵐ ω ∂μ, ∀ x, moved (ordinary F p₀) u ω b x = p₀ (F.b (u x) (F.shift b ω)) := by
  let _ := e.exp.symm.secondCountableTopology
  obtain ⟨_,lip⟩ := h.moved_lip hu H
  obtain ⟨_,lip'⟩ := h.shifted_lip hu H
  open TopologicalSpace in
    filter_upwards [ae_all_iff.mpr (fun n => F.rule b (u (denseSeq G n)))] with ω he
  apply congrFun
  apply (TopologicalSpace.denseRange_denseSeq G).equalizer (lip ω b).continuous
    (lip' (F.shift b ω)).continuous
  funext n
  simp only [Function.comp_apply,moved,ordinary,he,abelian_product Q p₀ kill,add_sub_cancel_left]

end QINilpotent.PaperI.Geometry
