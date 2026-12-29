module

public import QINilpotent.PaperII.FlagVolume.Omission

/-! The omitted direction has weight one. Thus the form has the
correct weight for the target divergence identity. -/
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

theorem form_weight (h : IsCompl P Q) (g : Graded H P) (f : Graded H Q)
    (hu : ∀ a, (u a : L) ∈ stratum e i (d a)) (hv : i v ∈ P)
    (sum : (∑ a, (d a+1)) = q+1) : formWeight e D q (omitForm h u ⟨i v,hv⟩) := by
  intro r hr
  let Y : P := ⟨i v,hv⟩
  let A := action g hr
  have eq := interior_pull u Y A
  have ay : A Y = r • Y := Subtype.ext (H.linear_first hr v)
  have he : interior u (r • Y) = r • interior u Y := map_smul _ _ _
  have s (α : Form P n) : (r • α).compContinuousLinearMap A =
      r • (α.compContinuousLinearMap A) := rfl
  rw [ay,he,s,show A.det = _ from det g hu hr,sum,pow_succ',← smul_smul] at eq
  have e' := smul_right_injective _ hr.ne' eq
  change (interior u Y).compContinuousLinearMap ((proj h).comp (D.linear e r)) = _
  rw [commute h g f hr]
  change ((interior u Y).compContinuousLinearMap A).compContinuousLinearMap (proj h) = _
  rw [e']
  rfl

theorem form_closed (h : IsCompl P Q) (f : Graded H Q) (hv : i v ∈ P)
    (nz : i v ≠ 0) (sub : Stable e (Q ⊔ ℝ ∙ i v))
    (wt : formWeight e D q (omitForm h u ⟨i v,hv⟩)) :
    Closed e (omitForm h u ⟨i v,hv⟩) :=
  (kills h u ⟨i v,hv⟩).closed sub (graded_line f v) (codim h u hv nz) wt

end QINilpotent.PaperII.FlagVolume
