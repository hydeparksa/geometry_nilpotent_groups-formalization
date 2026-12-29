module

public import QINilpotent.PaperII.Coercivity.Comparison

/-! Control by a homology test vanishing at the identity. Constants
are absorbed into the test. Finite comparison therefore applies along
all the linear maps used in red:test. -/
@[expose] public section
namespace QINilpotent.PaperII.Coercivity
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Representation Homology Detection Cartan
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {n j : ℕ}
    {M : Subgroup (V ≃ₗ[ℝ] V)} {m : ℝ} {f g : (V ≃ₗ[ℝ] V) → ℝ}

def Controlled (H : Stratified e D i c) (M : Subgroup (V ≃ₗ[ℝ] V)) (m : ℝ)
    (f : (V ≃ₗ[ℝ] V) → ℝ) : Prop :=
  ∃ P, HomologyTest e D P ∧ P 1 = 0 ∧
    ∀ a ∈ M, InBounds m a → ∀ A, Realises H a A → f a ≤ P A

theorem Controlled.mono (h : Controlled H M m g)
    (d : ∀ a ∈ M, InBounds m a → f a ≤ g a) : Controlled H M m f := by
  obtain ⟨P,t,z,b⟩ := h
  exact ⟨P,t,z,fun a u v A k => (d a u v).trans (b a u v A k)⟩

theorem controlled_zero : Controlled H M m (fun _ => 0) :=
  ⟨_,HomologyTest.const 0,rfl,fun _ _ _ _ _ => le_rfl⟩

theorem Controlled.add (h : Controlled H M m f) (k : Controlled H M m g) :
    Controlled H M m (fun a => f a + g a) := by
  obtain ⟨P,t,z,b⟩ := h
  obtain ⟨Q,s,d,c⟩ := k
  exact ⟨_,t.add s,by rw [Pi.add_apply,z,d,add_zero],
    fun a u v A w => add_le_add (b a u v A w) (c a u v A w)⟩

theorem Controlled.smul (h : Controlled H M m f) {r : ℝ} (a : 0 ≤ r) :
    Controlled H M m (fun b => r * f b) := by
  obtain ⟨P,t,z,b⟩ := h
  exact ⟨_,t.smul r,by rw [Pi.smul_apply,z,smul_zero],
    fun x u v A w => mul_le_mul_of_nonneg_left (b x u v A w) a⟩

theorem controlled_sum {ι : Type*} (q : ι → (V ≃ₗ[ℝ] V) → ℝ)
    (h : ∀ j, Controlled H M m (q j)) (s : Finset ι) :
    Controlled H M m (fun a => ∑ j ∈ s, q j a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (controlled_zero (H := H) (M := M) (m := m))
  | insert j s d ih =>
    simp only [Finset.sum_insert d]
    exact (h j).add ih

theorem controlled_family {E F Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ E] {ι : Type*}
    (p : (V ≃ₗ[ℝ] V) → E) (u : ι → E →ₗ[ℝ] F) (b : E →ₗ[ℝ] Z)
    (k : ∀ x, (∀ j, u j x = 0) → b x = 0)
    (h : ∀ j, Controlled H M m (fun a => ‖u j (p a)‖^2)) :
    Controlled H M m (fun a => ‖b (p a)‖^2) := by
  obtain ⟨s,C,c,d⟩ := compare_family u b k
  exact ((controlled_sum (fun j a => ‖u j (p a)‖^2) h s).smul c).mono
    (fun a _ _ => d (p a))

end QINilpotent.PaperII.Coercivity
