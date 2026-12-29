module

public import QINilpotent.PaperII.FlagVolume.Cycle

/-! Projection along a graded complement commutes with dilations.
The determinant on its range reads off the weight of the volume. -/
@[expose] public section
namespace QINilpotent.PaperII.FlagVolume
open Module Filter Topology Set Metric Variation Adapted Forms Homology
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {n j : ℕ}
    {K P Q : Submodule ℝ L} {x y z : L} {α : Form L n} {q : ℕ}
    {v : V} {u : Basis (Fin (n+1)) ℝ P} {d : Fin (n+1) → ℕ}

noncomputable def proj (h : IsCompl P Q) : L →L[ℝ] P :=
  (P.projectionOnto Q h).toContinuousLinearMap

theorem proj_left (h : IsCompl P Q) (x : P) : proj h x = x :=
  Submodule.projectionOnto_apply_left h x

theorem proj_zero (h : IsCompl P Q) (hx : x ∈ Q) : proj h x = 0 :=
  (Submodule.projectionOnto_apply_eq_zero_iff h).mpr hx

noncomputable def action (g : Graded H P) {r : ℝ} (hr : 0 < r) : P →L[ℝ] P :=
  ((D.linear e r).comp P.subtypeL).codRestrict P fun x => g.dilate hr x.property

theorem commute (h : IsCompl P Q) (g : Graded H P) (f : Graded H Q)
    {r : ℝ} (hr : 0 < r) : (proj h).comp (D.linear e r) = (action g hr).comp (proj h) := by
  apply ContinuousLinearMap.ext
  intro x
  have eq : proj h (D.linear e r (x - (proj h x : L))) = 0 :=
    proj_zero h (f.dilate hr (Submodule.sub_projection_mem h x))
  rw [map_sub,map_sub,sub_eq_zero] at eq
  exact eq.trans (Submodule.projectionOnto_apply_of_mem_left h (g.dilate hr (proj h x).property))

omit [FiniteDimensional ℝ L] in
theorem det (g : Graded H P) (hu : ∀ a, (u a : L) ∈ stratum e i (d a))
    {r : ℝ} (hr : 0 < r) : (action g hr).det = r ^ (∑ a, (d a + 1)) := by
  let A := (action g hr).toLinearMap
  have eq : LinearMap.toMatrix u u A =
      Matrix.diagonal (fun a => r ^ (d a+1)) := by
    ext a b
    have hu' : A (u b) = r ^ (d b + 1) • u b := Subtype.ext (H.weight (hu b) hr)
    rw [LinearMap.toMatrix_apply,hu',map_smul,Basis.repr_self,Matrix.diagonal_apply,smul_apply]
    by_cases h : a = b
    · simp [h]
    · simp [h]
  change A.det = _
  rw [← LinearMap.det_toMatrix u,eq,Matrix.det_diagonal,Finset.prod_pow_eq_pow_sum]

end QINilpotent.PaperII.FlagVolume
