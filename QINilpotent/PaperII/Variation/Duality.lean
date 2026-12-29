module

public import QINilpotent.PaperII.Variation.Bounds

/-! A uniform contact error bound implies a bound for the
first variation. Testing with a scalar functional killing the
controlled families makes the horizontal constraint exact. The
commutator argument can then be applied without error terms. -/
@[expose] public section
namespace QINilpotent.PaperII.Variation
open Module NNReal MeasureTheory Filter Topology Metric Set Weak Cartan
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [FiniteDimensional ℝ L]
    {Ω : Set G} {k : Test e Ω →ₗ[ℝ] L}
    {ι : Type*}

noncomputable def combined (F : (ι → ℝ) →ₗ[ℝ] ℝ) (u : ι → Test e Ω →ₗ[ℝ] L) :=
  (vectorFunctional F).comp (LinearMap.pi u)

omit [IsTopologicalGroup G] in
theorem combined_apply (F : (ι → ℝ) →ₗ[ℝ] ℝ) (u : ι → Test e Ω →ₗ[ℝ] L) (ζ : Test e Ω) :
    combined F u ζ = vectorFunctional F (fun j => u j ζ) := rfl

theorem combined_differential (F : (ι → ℝ) →ₗ[ℝ] ℝ) (u : ι → Test e Ω →ₗ[ℝ] L)
    (ζ : Test e Ω) (x : L) :
    differential H (combined F u) ζ x =
      vectorFunctional F (fun j => differential H (u j) ζ x) := by
  simp only [differential_apply,combined_apply]
  have h := vectorFunctional_map F (fun j => u j ζ) (e.ad x).toLinearMap
  change e.ad x _ = vectorFunctional F (fun j => e.ad x (u j ζ)) at h
  rw [h,← map_neg,← map_add]
  rfl

theorem combined_matrix (F : (ι → ℝ) →ₗ[ℝ] ℝ) (u : ι → Test e Ω →ₗ[ℝ] L) (ζ : Test e Ω) :
    ((combined F u).comp ((testField H.smooth Ω).flip ζ)).toContinuousLinearMap =
      vectorFunctional F (fun j => ((u j).comp ((testField H.smooth Ω).flip ζ)).toContinuousLinearMap) := by
  ext x
  exact (vectorFunctional_map F
    (fun j => ((u j).comp ((testField H.smooth Ω).flip ζ)).toContinuousLinearMap)
    (ContinuousLinearMap.apply ℝ L x).toLinearMap).symm

def ApproxContact (w : ι → ℝ) (u : ι → Test e Ω →ₗ[ℝ] L) :=
  ∀ (ζ : Test e Ω) (v : V), ∃ (z : ι → L) (C : ℝ), 0 ≤ C ∧
    (∀ j, z j ∈ stratum e i 0) ∧ ∀ j, ‖differential H (u j) ζ (i v) - z j‖ ≤ C*w j

theorem ApproxContact.contact {w : ι → ℝ} {u : ι → Test e Ω →ₗ[ℝ] L}
    (hu : ApproxContact H w u) {F : (ι → ℝ) →ₗ[ℝ] ℝ}
    (hf : F ∈ (controlled w).dualAnnihilator) : Contact H (combined F u) := by
  intro φ v
  rw [combined_differential]
  obtain ⟨z,C,hc,hz,h⟩ := hu φ v
  exact kill_modulo hf hz hc h

theorem ApproxContact.estimate {w : ι → ℝ} {u : ι → Test e Ω →ₗ[ℝ] L}
    (hu : ApproxContact H w u) (ζ : Test e Ω) {P : (L →L[ℝ] L) → ℝ}
    (hp : HomologyTest e D P) (hs : Stationary e i P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j, ‖fderiv ℝ P (ContinuousLinearMap.id ℝ L)
      ((u j).comp ((testField H.smooth Ω).flip ζ)).toContinuousLinearMap‖ ≤ C*w j := by
  apply control_of_annihilators (w := w)
    (u := fun j => fderiv ℝ P (ContinuousLinearMap.id ℝ L)
      ((u j).comp ((testField H.smooth Ω).flip ζ)).toContinuousLinearMap)
  intro F hf
  have eq := (hu.contact H hf).stationary H ζ hp hs
  rw [combined_matrix H F u ζ] at eq
  exact (vectorFunctional_eval F (fun j => ((u j).comp ((testField H.smooth Ω).flip ζ)).toContinuousLinearMap)
    (fderiv ℝ P (ContinuousLinearMap.id ℝ L)).toLinearMap).symm.trans eq

end QINilpotent.PaperII.Variation
