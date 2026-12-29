module

public import QINilpotent.PaperII.Centre.Weights
public import QINilpotent.PaperII.Assignment.Retraction
public import QINilpotent.PaperII.Retract.Splitting

/-! The trace dual of a central weight exposes just that weight. Thus
the orthogonal projection has a graded lift, killing all other summands. -/
@[expose] public section
namespace QINilpotent.PaperII.Centre
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {n j : ℕ}
    {T : Submodule ℝ (V →L[ℝ] V)} {α β : T →ₗ[ℝ] ℝ}

open Retract Assignment Stratified

theorem SymmetricCentre.exposes (z : SymmetricCentre (fullGroup H.horizontal) T)
    (irr : Adapted.Irreducible (fullGroup H.horizontal)) (u : α ∈ hWeights T) :
    Exposes (sharp T α) (α (sharp T α)) {α} := by
  refine ⟨singleton_subset_iff.mpr u,?_,?_⟩
  · intro β v
    rcases eq_or_ne β α with rfl|n
    · exact le_rfl
    exact (z.strict irr u v n).le
  intro β v
  rw [mem_singleton_iff]
  exact ⟨fun e => by rw [e],fun e => by_contra fun n => (z.strict irr u v n).ne e⟩

theorem SymmetricCentre.coordinate (z : SymmetricCentre (fullGroup H.horizontal) T)
    (irr : Adapted.Irreducible (fullGroup H.horizontal)) (u : α ∈ hWeights T) :
    ∃ R, Coordinate H (spaces T) (hSpace T α) R := by
  let E := hSpace T α
  have m := projection_limit (z.exposes irr u) z.commuting
  rw [face_singleton] at m
  have l := extend_lift H m
  obtain ⟨R,g,k⟩ := corestrict H E l (Submodule.starProjection_apply_mem _)
  refine ⟨R,g,fun x => Subtype.ext ((k _).trans (fixes (E := E) l
    (fun _ hx => Submodule.starProjection_eq_self_iff.mpr hx) x.property)),?_⟩
  rintro _ ⟨β,_,rfl⟩ ne v hv
  have n : β ≠ α := fun e => ne (congrArg (hSpace T) e)
  have zero := (Submodule.starProjection_apply_eq_zero_iff E).mpr
    (z.commuting.orthogonal_spaces n hv)
  apply Subtype.ext
  rw [k]
  exact (l.first v).trans ((congrArg i zero).trans (map_zero i))

end QINilpotent.PaperII.Centre
