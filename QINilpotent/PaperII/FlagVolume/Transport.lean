module

public import QINilpotent.PaperII.FlagVolume.Hit
public import QINilpotent.PaperII.Assignment.Recognition

/-! Transport the cycle in every possible way carrying E onto F.
If a block carries F back to E, its own inverse gives a non-zero
contraction. -/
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
    [FiniteDimensional ℝ V] {E F : Submodule ℝ V}
    {a' : V ≃ₗ[ℝ] V} {U : L →L[ℝ] L} {C : Chain L (n+1)}

def family (H : Stratified e D i c) (E F : Submodule ℝ V) (C : Chain L (n+1)) :=
  {z | ∃ b U, Realises H b U ∧ E.map b.toLinearMap = F ∧ z = pushChain U _ C}

omit [FiniteDimensional ℝ V] in
theorem transported {z : Chain L (n+1)} (hz : z ∈ family H E F C)
    (hc : C ∈ cycles e D n j) : z ∈ cycles e D n j := by
  obtain ⟨_,_,m,_,rfl⟩ := hz
  exact push_cycle m hc

theorem inverse_member (m : Realises H a A) (f : F.map a.toLinearMap = E)
    (C : Chain L (n+1)) : ∃ z ∈ family H E F C, pushChain A _ z = C := by
  obtain ⟨U,k⟩ := realisation (H := H) ((fullGroup H.horizontal).inv_mem (m.mem H))
  refine ⟨_,⟨a⁻¹,U,k,Assignment.map_back f,rfl⟩,?_⟩
  have t := Retract.extend_eq (Character.product m k)
  rw [mul_inv_cancel] at t
  have eq : A*U = 1 := t.symm.trans (Retract.extend_one H)
  rw [Character.push_mul,eq,Character.push_one]

omit [FiniteDimensional ℝ V] in
theorem initial (H : Stratified e D i c) (h : IsCompl P Q) (u : Basis (Fin (n+1)) ℝ P)
    (m : i v ∈ P) : b H (simple (P.subtypeL ∘ u)) (omitForm h u ⟨i v,m⟩) = v := by
  have eq : (proj h).comp P.subtypeL = 1 := ContinuousLinearMap.ext (proj_left h)
  rw [hit H h u m P.subtypeL ⟨i v,m⟩ rfl,eq,show (1 : P →L[ℝ] P).det = 1 from
    LinearMap.det_id,one_smul]

theorem Splitting.transported (s : Splitting H E P Q) (u : Basis (Fin (n+1)) ℝ P)
    (hv : v ∈ E) (m : Realises H a A)
    {z : Chain L (n+1)} (hz : z ∈ family H E F (simple (P.subtypeL ∘ u))) :
    ∃ r : ℝ, b H (pushChain A _ z) (omitForm s.comp u ⟨i v,s.incl v hv⟩) = r • v ∧
      (r ≠ 0 → F.map a.toLinearMap = E) := by
  obtain ⟨b,U,k,hf,he⟩ := hz
  rw [he,Character.push_mul,← hf,← Submodule.map_comp,
    show a.toLinearMap.comp b.toLinearMap = (a*b).toLinearMap from rfl]
  exact s.parallel u hv (Character.product m k)

end QINilpotent.PaperII.FlagVolume
