module

public import QINilpotent.PaperII.Diagram.Generation

/-! Paper II §7, mult:root. The parameter space is the
negative root space with the scalar product in Strings.parameterCore. -/
@[expose] public section
namespace QINilpotent.PaperII.Diagram
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}

structure RootCalculus (G : Subgroup (V ≃ₗ[ℝ] V)) (α : T →ₗ[ℝ] ℝ) : Prop where
  sl2 : ∀ X ∈ rootSpace G T (-α), br (X†) X = dot α X X • (coroot α).val ∧
    br (coroot α).val X = -(2 : ℝ) • X
  string : ∀ X, UnitLowering G α X → ∀ (x : V) (q : ℝ), (coroot α).val x = q • x →
    (X†) x = 0 → ∀ k : ℕ, (X†) ((X ^ (k+1)) x) = ((k+1 : ℝ) * (q-k)) • (X ^ k) x
  length : ∀ X, UnitLowering G α X → ∀ (x : V) (q : ℝ), (coroot α).val x = q • x →
    (X†) x = 0 → x ≠ 0 → ∃ k : ℕ, q = k ∧ (X ^ k) x ≠ 0 ∧ (X ^ (k+1)) x = 0
  isometric : ∀ X, UnitLowering G α X → ∀ (x y : V) (n : ℕ),
    (coroot α).val x = (n : ℝ) • x → (X†) x = 0 → (coroot α).val y = (n : ℝ) • y →
    (X†) y = 0 → dist ((n.factorial : ℝ)⁻¹ • (X ^ n) x) ((n.factorial : ℝ)⁻¹ • (X ^ n) y) = dist x y
  reflection : ∀ X, UnitLowering G α X → weyl X ∈ principal (K G) ∧
    ∀ H : T, rot (weyl X) H.val = H.val - α H • (coroot α).val
  rotations : ∀ X ∈ rootSpace G T (-α), ∀ Y ∈ rootSpace G T (-α),
    rotation α X Y ∈ skewCentraliser G T ∧ (Reduced G α → ∀ Z ∈ rootSpace G T (-α),
      br (rotation α X Y) Z = (2 : ℝ) • (dot α Y Z • X - dot α X Z • Y))

theorem mult_root (c : Chamber G D) :
    (∀ α ∈ positive G D, RootCalculus G α) ∧
    ∀ M, BracketClosed M → (∀ α ∈ nodes G D, rootSpace G T (-α) ≤ M) → lowering G D ≤ M := by
  refine ⟨?_,fun _ => generate c⟩
  intro α a
  have h := ne_of_positive a
  exact {
    sl2 := fun _ m => ⟨commutator c h m,lower_relation h m⟩
    string := fun _ u _ _ => u.string c h
    length := fun _ u _ _ => u.length c h
    isometric := fun _ u _ _ _ => u.isometric c h
    reflection := fun _ u => ⟨u.weyl_mem c,u.conjugate c h⟩
    rotations := fun _ m _ b => ⟨neutral c h m b,fun r _ => mult_reduced c h r m b⟩ }

end QINilpotent.PaperII.Diagram
