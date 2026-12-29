module

public import QINilpotent.PaperII.Assignment.Coordinates

/-! One fixed automorphism transports the volume vector to the source
summand. The retraction then detects exactly the return to the target. -/
@[expose] public section
namespace QINilpotent.PaperII.Assignment
open Module Filter Topology Set Metric MeasureTheory Measure NNReal
open scoped ContDiff

open Forms Variation Stratified Retract Homology
variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {n j : ℕ}
    {b' : V ≃ₗ[ℝ] V} {U : L →L[ℝ] L} {E F W : Submodule ℝ V}
    {R : L →L[ℝ] leafSpace e i E} {s : Set (Submodule ℝ V)}

theorem Coordinate.multiplier (h : Coordinate H s E R)
    (u : Basis (Fin (n+1)) ℝ (leafSpace e i E)) (v : E) (pos : 0 < n)
    (m : Realises H b' U) (t : E.map b'.toLinearMap = F) (p : Realises H a A)
    (mem : F.map a.toLinearMap ∈ s) :
    ∃ r : ℝ, b H (Forms.push A (simple ((U.comp (inclusion e i E)) ∘ u)))
        ((interior u (leafIncl e i E v)).compContinuousLinearMap R) = r • v.val ∧
        (r ≠ 0 ↔ F.map a.toLinearMap = E) := by
  let j := inclusion e i E
  let X := A.comp (U.comp j)
  let Y := leafIncl e i E v
  have eq : Forms.push A (simple ((U.comp j) ∘ u)) = simple (X ∘ u) := by
    apply ContinuousLinearMap.ext
    intro α
    rfl
  have image (z : leafSpace e i E) : X z ∈ leafSpace e i (F.map a.toLinearMap) := by
    have hu : U z.val ∈ leafSpace e i F :=
      preserves_leaf H (lifts m) (fun x hx => t ▸
        (show b' x ∈ E.map b'.toLinearMap from ⟨x,hx,rfl⟩)) z.property
    exact preserves_leaf H (F := F.map a.toLinearMap) (lifts p) (fun x hx => ⟨x,hx,rfl⟩) hu
  rw [b,eq]
  by_cases f : F.map a.toLinearMap = E
  · have inj : Function.Injective X := (linear_injective p).comp
      ((linear_injective m).comp Subtype.val_injective)
    have fix (x : leafSpace e i E) : j (R (X x)) = X x :=
      congrArg Subtype.val (h.retract ⟨_,f ▸ image x⟩)
    obtain ⟨r,nz,mul⟩ := volume_hit u Y R X j inj fix
    refine ⟨r,?_,iff_of_true nz f⟩
    rw [mul,map_smul]
    exact congrArg (r • ·) (H.first_incl v.val)
  · refine ⟨0,?_,iff_of_false (not_not.mpr rfl) f⟩
    rw [volume_miss u Y R X pos (fun x => h.zero mem f (image x)),map_zero,zero_smul]

end QINilpotent.PaperII.Assignment
