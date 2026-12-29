module

public import QINilpotent.PaperII.Retract.Extension

/-! Identities on a horizontal space extend to the algebra it
generates. We allow singular substitutions throughout. -/
@[expose] public section
namespace QINilpotent.PaperII.Retract
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Representation Forms Homology Euler Stratified
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {n j : ℕ}
    {E F : Submodule ℝ V} {P Q X : V →L[ℝ] V} {B : L →L[ℝ] L}

omit [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ L] in
theorem agree (u : Lift e i P A.toLinearMap) (v : Lift e i Q B.toLinearMap)
    (h : ∀ x ∈ E, P x = Q x) {z : L} (hz : z ∈ leafSpace e i E) : A z = B z := by
  let S := A.toLinearMap.eqLocus B.toLinearMap
  have le : leafSpace e i E ≤ S := by
    refine iSup_le (stratum_le ?_ ?_)
    · intro x
      exact LinearMap.mem_eqLocus.mpr ((u.first x.val).trans
        ((congrArg i (h _ x.property)).trans (v.first x.val).symm))
    · intro x y hy
      exact LinearMap.mem_eqLocus.mpr ((u.generator x.val y).trans
        (by rw [h _ x.property,LinearMap.mem_eqLocus.mp hy]; exact (v.generator x.val y).symm))
  exact le hz

omit [FiniteDimensional ℝ L] in
theorem fixes (u : Lift e i P A.toLinearMap)
    (h : ∀ x ∈ E, P x = x) {z : L} (hz : z ∈ leafSpace e i E) : A z = z :=
  agree u (B:=1) (Q:=1) ⟨fun _ => rfl,fun _ _ => rfl⟩ h hz

omit [FiniteDimensional ℝ L] in
theorem preserves_leaf (H : Stratified e D i c) (u : Lift e i P A.toLinearMap)
    (h : ∀ x ∈ E, P x ∈ F) {z : L} (hz : z ∈ leafSpace e i E) : A z ∈ leafSpace e i F := by
  have first (x : V) (hx : x ∈ E) : i (P x) ∈ leafSpace e i F :=
    mem_algebraSpan (mem_first_stratum e (i.comp F.subtype) ⟨P x,h x hx⟩)
  have le : leafSpace e i E ≤ (leafSpace e i F).comap A.toLinearMap := by
    refine iSup_le (stratum_le ?_ ?_)
    · intro x
      rw [Submodule.mem_comap,LinearMap.comp_apply,Submodule.subtype_apply,u.first]
      exact first x x.property
    · intro x y hy
      rw [Submodule.mem_comap,LinearMap.comp_apply,Submodule.subtype_apply,u.generator]
      exact closed_algebraSpan H.smooth (first x x.property) hy
  exact le hz

omit [FiniteDimensional ℝ L] in
theorem lands (H : Stratified e D i c) (u : Lift e i P A.toLinearMap)
    (h : ∀ x, P x ∈ E) (z : L) : A z ∈ leafSpace e i E := by
  have first (x : V) : i (P x) ∈ leafSpace e i E :=
    mem_algebraSpan (mem_first_stratum e (i.comp E.subtype) ⟨P x,h x⟩)
  have eq : (leafSpace e i E).comap A.toLinearMap = ⊤ := by
    refine H.eq_top ?_ ?_
    · intro x
      rw [Submodule.mem_comap,u.first]
      exact first x
    · intro x y hy
      rw [Submodule.mem_comap,u.generator]
      exact closed_algebraSpan H.smooth (first x) hy
  exact (show z ∈ (leafSpace e i E).comap A.toLinearMap from eq.symm ▸ Submodule.mem_top)

end QINilpotent.PaperII.Retract
