module

public import QINilpotent.PaperII.Differentiation.LipschitzHom
public import QINilpotent.PaperII.Differentiation.TangentProjection

/-! Pansu differentiation for Lipschitz self-maps. The projected
increments identify the tangents on horizontal lines. Generation
and uniqueness of Lipschitz lifts give both uniqueness of the tangent
and its multiplication law. -/
@[expose] public section
namespace QINilpotent.PaperII
open MeasureTheory Measure NNReal TopologicalSpace

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [FiniteDimensional ℝ L] {K : ℝ≥0} {x : G} {F A B : G → G}

theorem uniqueIncrements.same (h : uniqueIncrements H.horizontal F x)
    (ha : tangentMap D F x A) (hb : tangentMap D F x B) (y : G) :
    H.horizontal.p (A y) = H.horizontal.p (B y) := by
  let q (z : G) := H.horizontal.p (A z) - H.horizontal.p (B z)
  have inv (v : V) (z : G) : q (z * H.horizontal.lift v) = q z := by
    unfold q
    rw [sub_eq_iff_eq_add.mp (h ha hb v z),sub_eq_iff_eq_add.mp (h hb hb v z),
      add_sub_add_left_eq_sub]
  exact sub_eq_zero.mp ((H.generates.constant inv y).trans (by simp [q,ha.one,hb.one]))

theorem uniqueIncrements.add (h : uniqueIncrements H.horizontal F x)
    (ha : tangentMap D F x A) (y z : G) :
    H.horizontal.p (A (y*z)) = H.horizontal.p (A y) + H.horizontal.p (A z) := by
  let q (u : G) := H.horizontal.p (A (y*u)) - H.horizontal.p (A u)
  have inv (v : V) (u : G) : q (u * H.horizontal.lift v) = q u := by
    unfold q
    rw [← mul_assoc,sub_eq_iff_eq_add.mp (h ha ha v (y*u)),sub_eq_iff_eq_add.mp (h ha ha v u),
      add_sub_add_left_eq_sub]
  exact sub_eq_iff_eq_add.mp ((H.generates.constant inv z).trans (by
    simp [q,ha.one,H.horizontal.one]))

variable [LocallyCompactSpace G] [IsIsometricSMul G G]

theorem Stratified.differentiates (hf : LocallyLipschitz F)
    (h : uniqueIncrements H.horizontal F x) : ∃ a, blockAt H.horizontal F x a := by
  obtain ⟨A,ha⟩ := tangent_exists D x F hf
  obtain ⟨_,lip⟩ := ha.exists_lip hf
  have lim : limitAt D F x A := converges_of_unique D x F hf fun _ hb => by
    obtain ⟨_,lb⟩ := hb.exists_lip hf
    exact H.map_unique lb lip (hb.one.trans ha.one.symm) (h.same H hb ha)
  let T : G →* G := ⟨⟨A,ha.one⟩,H.mul_of_projection lip ha.one (h.add H ha)⟩
  obtain ⟨a,lift⟩ := H.hom_lift (A := T) lip
  exact ⟨a,T,lim,H.hom_graded lift,lift⟩

variable [FiniteDimensional ℝ V] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    (μ : Measure G) [IsHaarMeasure μ]

theorem Stratified.ae_block_local (hf : LocallyLipschitz F) :
    ∀ᵐ x ∂μ, ∃ a, blockAt H.horizontal F x a :=
  (ae_uniqueIncrements H.horizontal μ hf).mono fun _ h => H.differentiates hf h

theorem Stratified.ae_block (hf : LipschitzWith K F) :
    ∀ᵐ x ∂μ, ∃ a, blockAt H.horizontal F x a :=
  H.ae_block_local μ hf.locallyLipschitz

end QINilpotent.PaperII
