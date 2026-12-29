module

public import QINilpotent.PaperII.Relation.Assignment
public import QINilpotent.PaperII.Retract.Map

/-! Inclusion of an internal bivector into the horizontal space
is injective and its contractions stay in the given subspace. -/
@[expose] public section
namespace QINilpotent.PaperII.Relation
open Module Filter Topology Set Metric Weak Forms MeasureTheory NNReal
open MeasureTheory.Measure (IsHaarMeasure)
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
    {ξ η ζ : V →L[ℝ] ℝ} {C : Form V 2 →L[ℝ] ℂ}
    {A : V →ₗ[ℝ] V} {J K : V →L[ℝ] V} {a : G → ℂ}
    {P : L →L[ℝ] L} {b χ : G → ℝ} {x y : G}
    {E F W : Submodule ℝ V} {v w : V} {s : Set (Submodule ℝ V)}
    [LocallyCompactSpace G] [IsIsometricSMul G G] {B : G ≃ G} {k l : ℝ≥0}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [SecondCountableTopology G] {S : G → Prop}
open Assignment
variable {ι : Type*} [Finite ι] {R : ι → Submodule ℝ V} {j d : ι}

open Retract

omit [FiniteDimensional ℝ L] in
theorem include_injective (E : Submodule ℝ V) (n : ℕ) :
    Function.Injective (Retract.along E.subtypeL n) := by
  obtain ⟨p,hp⟩ := E.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr E.injective_subtype)
  intro x y he
  apply ContinuousLinearMap.ext
  intro α
  have eq : (α.compContinuousLinearMap p.toContinuousLinearMap).compContinuousLinearMap
      E.subtypeL = α := by
    apply ContinuousAlternatingMap.ext
    intro w
    change α ((p.comp E.subtype) ∘ w) = _
    rw [hp]
    rfl
  have f := DFunLike.congr_fun he (α.compContinuousLinearMap p.toContinuousLinearMap)
  rwa [along_apply,along_apply,eq] at f

omit [FiniteDimensional ℝ L] in
theorem include_supported (z : Chain E 2) : Supported (Retract.along E.subtypeL 2 z) E := by
  intro ξ
  let w := contract z (cov (ξ.comp E.subtypeL))
  have eq : contract (Retract.along E.subtypeL 2 z) (cov ξ) = E.subtypeL w := by
    apply form_sep
    intro η
    rw [contract_eq,along_apply]
    change z ((area η ξ).compContinuousLinearMap E.subtypeL) = (η.comp E.subtypeL) w
    rw [area_pull]
    exact (contract_eq _ _ _).symm
  rw [eq]
  exact w.property

theorem internal (r : Decomposition H.horizontal R) (hf : LipschitzWith k B)
    (hi : LipschitzWith l B.symm) {z : Chain (R j) 2}
    (h : RelationOn e (i.comp (R j).subtype) z) (n : z ≠ 0) :
    ∃ d, constantAssignment H.horizontal μ B (R j) (R d) :=
  constant r hf hi (fun α => h α) (include_supported z)
    ((map_ne_zero_iff _ (include_injective (R j) 2)).mpr n)

end QINilpotent.PaperII.Relation
