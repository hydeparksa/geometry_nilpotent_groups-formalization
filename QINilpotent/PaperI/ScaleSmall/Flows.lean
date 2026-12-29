module

public import QINilpotent.PaperI.ScaleSmall.LittleAll

/-! The velocity along a flow is orthogonal to its invariants, even when the flow is not ergodic. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ContDiff Pointwise

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {G : Type*} [Group G] {S : Action G (Hilbert μ)}
variable [IsProbabilityMeasure μ] [TopologicalSpace G] [IsTopologicalGroup G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {α : L →ₗ[ℝ] Hilbert μ} (T : Spatial S) (strong : S.Strong) (ha : ∀ a, All (α a))
variable (red : ∀ a, α a ∈ (Space.fixed S ⊤).Wᗮ) [FiniteDimensional ℝ L]
    {c : ℕ} (C : CentralFiltration e c)

omit [IsProbabilityMeasure μ] [IsTopologicalGroup G] in
theorem Additive.fixed_step [SecondCountableTopology G] [Group.IsNilpotent G]
    {f : G → Hilbert μ} (strong : S.Strong) (h : Additive S f)
    (red : ∀ g, f g ∈ (Space.fixed S ⊤).Wᗮ)
    (g : G) {y : Hilbert μ} (hy : S.T g y = y) : ⟪y,f g⟫ = 0 := by
  obtain ⟨P,ht,hp⟩ := h.primitives strong
  have inv : S.T g⁻¹ y = y := by simpa only [hy] using S.inv_apply g y
  have he (j : ℕ) : ⟪y,(P j).P (f g)⟫ = 0 := by
    obtain ⟨p,hp⟩ := hp j
    rw [hp,inner_sub_right,S.adj,inv,sub_self]
  apply tendsto_nhds_unique ((innerSL ℝ y).continuous.continuousAt.tendsto.comp
    (ht _ (red g)))
  change Tendsto (fun j => ⟪y,(P j).P (f g)⟫) atTop (𝓝 0)
  simp only [he,tendsto_const_nhds]

include strong red C in
omit [IsProbabilityMeasure μ] in
theorem flow (ad : Additive S (Scalar.integral e S α)) (a : L) {y : Hilbert μ}
    (hy : ∀ t : ℝ, S.T (e.exp (t • a)) y = y) : ⟪y,α a⟫ = 0 := by
  let _ := nilpotent C
  let _ := e.exp.symm.secondCountableTopology
  have eq (s : ℝ) : ⟪y,Scalar.integral e S α (e.exp (s • a))⟫ = 0 :=
    ad.fixed_step strong (integral_centred strong red) _ (hy _)
  have hh := (innerSL ℝ y).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (Scalar.derivative (α := α) (e := e) strong a)
  change HasDerivAt (fun s : ℝ => ⟪y,Scalar.integral e S α (e.exp (s • a))⟫) ⟪y,α a⟫ 0 at hh
  simp_rw [eq] at hh
  exact hh.unique (hasDerivAt_const _ _)

end QINilpotent.PaperI.Scaling
