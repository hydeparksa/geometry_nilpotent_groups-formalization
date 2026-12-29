module

public import QINilpotent.PaperII.OrbitForms.Projected

/-! The orbit can be detected measurably from the small frame alone.
One can project injectively after taking the adjoint of a representative. -/
@[expose] public section
namespace QINilpotent.PaperII.OrbitForms
open Module Filter Topology Set Metric NNReal Forms MeasureTheory Leaf
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped RealInnerProductSpace InnerProduct ContDiff
open MeasureTheory.Measure (IsHaarMeasure)
open Graph WeakMinor FormSpan MatrixGroup Variation Adapted Orbit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsAddHaarMeasure μ]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {χ : E → ℝ} {k l : ℝ≥0} {x : E} {d : ℕ} {w : Fin d → E}
    {f : E → V} {F : ℕ → E → V} {U : Filter ℕ} {α β : Form V d}
variable {a : E → ℝ} {v : Fin (d+1) → E} {G : Subgroup (V ≃ₗ[ℝ] V)}
    {R S : Submodule ℝ V} {A : V →L[ℝ] V}
variable {L : E →L[ℝ] V}

def Visible (G : Subgroup (V ≃ₗ[ℝ] V)) (R : Submodule ℝ V) (L : E →L[ℝ] V) : Prop :=
  ∃ A ∈ principal G, Function.Injective ((R.orthogonalProjectionOnto.comp A).comp L)

omit [MeasurableSpace E] [BorelSpace E] in
theorem isOpen_visible (G : Subgroup (V ≃ₗ[ℝ] V)) (R : Submodule ℝ V) :
    IsOpen {L : E →L[ℝ] V | Visible G R L} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro L ⟨A,m,t⟩
  let c := ContinuousLinearMap.compL ℝ E V R (R.orthogonalProjectionOnto.comp A)
  have w : IsOpen {P : E →L[ℝ] V | Function.Injective (c P)} :=
    ContinuousLinearMap.isOpen_injective.preimage c.continuous
  exact mem_of_superset (w.mem_nhds t) (fun _ x => ⟨A,m,x⟩)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Carries.visible (h : Carries G R L) (p : PolarGroup G)
    (j : Function.Injective L) : Visible G R L := by
  obtain ⟨A,m,t⟩ := h
  refine ⟨_,adj_principal p m,LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)⟩
  intro v hv
  obtain ⟨x,n,s⟩ := t v
  change A x = L v at s
  have b := (Submodule.mem_orthogonal' R _).mp
    (Submodule.orthogonalProjectionOnto_eq_zero_iff.mp
      (show R.orthogonalProjectionOnto ((A†) (L v)) = 0 from hv)) x n
  rw [ContinuousLinearMap.adjoint_inner_left,s,inner_self_eq_zero] at b
  exact j (b.trans (map_zero L).symm)

noncomputable def flag (G : Subgroup (V ≃ₗ[ℝ] V)) (R : Submodule ℝ V) (f : E → V) : E → ℝ :=
  {x | Visible G R (fderiv ℝ f x)}.indicator 1

theorem bounded (G : Subgroup (V ≃ₗ[ℝ] V)) (R : Submodule ℝ V) (f : E → V) :
    Bounded (flag G R f) := by
  have m : MeasurableSet {x | Visible G R (fderiv ℝ f x)} :=
    (isOpen_visible G R).measurableSet.preimage (measurable_fderiv ℝ f)
  refine ⟨measurable_const.indicator m,1,fun x => ?_⟩
  unfold flag
  by_cases h : Visible G R (fderiv ℝ f x) <;> simp [Set.indicator,h]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem flag_one : flag G R f x = 1 ↔ Visible G R (fderiv ℝ f x) := by
  by_cases h : Visible G R (fderiv ℝ f x) <;> simp [flag,Set.indicator,h]

end QINilpotent.PaperII.OrbitForms
