module

public import QINilpotent.PaperII.Homology.Spectral

/-! The projectors sum to the identity and commute with any linear
map preserving weights. In particular they commute with the differential. -/
@[expose] public section
namespace QINilpotent.PaperII.Homology
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Representation Forms Cartan
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {n j : ℕ}

noncomputable def project (H : Stratified e D i c) (n j : ℕ) :=
  Classical.choose (projection_exists H n j)

omit [FiniteDimensional ℝ V]

theorem project_closed (H : Stratified e D i c) (j : ℕ)
    {α : Form L n} (h : Closed e α) : Closed e (project H n j α) :=
  (projection_exists H n j).choose_spec.1 α h

theorem project_weight (H : Stratified e D i c) (j : ℕ) (α : Form L n) :
    formWeight e D j (project H n j α) :=
  (projection_exists H n j).choose_spec.2.1 α

theorem project_eval (H : Stratified e D i c) {C : Chain L n}
    (h : chainWeight e D j C) (α : Form L n) : C (project H n j α) = C α :=
  (projection_exists H n j).choose_spec.2.2.1 C h α

theorem Tuple.value (H : Stratified e D i c) {v : Fin n → L} {k : ℕ}
    (h : Tuple e i c k v) (j : ℕ) (α : Form L n) :
    project H n j α v = if k = j then α v else 0 :=
  (projection_exists H n j).choose_spec.2.2.2 k v h α

theorem project_sum (H : Stratified e D i c) (α : Form L n) :
    ∑ j ∈ Finset.range (n*(c+1)+1), project H n j α = α := by
  apply tuple_ext H
  intro k v h
  change simple v (∑ j ∈ Finset.range (n*(c+1)+1), project H n j α) = _
  rw [map_sum]
  simp only [simple_apply,h.value H,Finset.sum_ite_eq,Finset.mem_range,
    ite_eq_left (Nat.lt_succ_of_le h.bound)]

theorem project_pure (H : Stratified e D i c) {k : ℕ} {α : Form L n}
    (h : formWeight e D k α) (j : ℕ) :
    project H n j α = if k = j then α else 0 := by
  apply tuple_ext H
  intro l v hv
  rw [hv.value H]
  by_cases eq : l = k
  · subst l
    split <;> rfl
  have a : α v = 0 := by
    have u := hv.scale H (r := 2) (by norm_num) α
    rw [h 2 (by norm_num),smul_apply,smul_eq_mul] at u
    exact (mul_eq_mul_right_iff.mp u).resolve_left
      ((pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective.ne (Ne.symm eq))
  split <;> split <;> simp [a]

theorem project_natural (H : Stratified e D i c) {m : ℕ}
    (f : Form L n →ₗ[ℝ] Form L m)
    (w : ∀ ⦃k α⦄, formWeight e D k α → formWeight e D k (f α)) (j : ℕ) (α : Form L n) :
    project H m j (f α) = f (project H n j α) := by
  rw [← project_sum H α,map_sum,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [project_pure H (w (project_weight H k α)),project_pure H (project_weight H k α)]
  split <;> simp

theorem project_ce (H : Stratified e D i c) (j : ℕ) (α : Form L n) :
    project H (n+1) j (ce e α) = ce e (project H n j α) := by
  refine project_natural H (differential H n) ?_ j α
  intro k β h r hr
  change (ce e β).compContinuousLinearMap (D.linear e r) = r^k • ce e β
  rw [← ce_pull H (H.linear_ad hr),h r hr,ce_smul]

theorem project_scale (H : Stratified e D i c) (j : ℕ) {r : ℝ} (hr : 0 < r)
    (α : Form L n) :
    project H n j (α.compContinuousLinearMap (D.linear e r)) = r^j • project H n j α := by
  apply tuple_ext H
  intro k v h
  rw [h.value H,h.scale H hr,smul_apply,h.value H,smul_eq_mul]
  split
  · subst k; rfl
  · rw [mul_zero]

end QINilpotent.PaperII.Homology
