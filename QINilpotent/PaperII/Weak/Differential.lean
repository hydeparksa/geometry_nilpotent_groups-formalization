module

public import QINilpotent.PaperII.Weak.Tests
public import QINilpotent.PaperII.FiniteType.ContactBound

/-! Paper II §2, red:module. The weak derivative is the negative
transpose of the test derivative. The algebraic identities hold on
the entire dual, so distributional continuity is unnecessary here. -/
@[expose] public section
namespace QINilpotent.PaperII.Weak
open Module FiniteType

variable {G L V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {Ω : Set G}

abbrev Functional (e : ExpChart G L) (Ω : Set G) := Test e Ω →ₗ[ℝ] ℂ

noncomputable def weakField (law : smoothLaw e) (Ω : Set G) :
    L →ₗ[ℝ] End ℂ (Functional e Ω) where
  toFun v := {
    toFun f := -(f.comp (testField law Ω v))
    map_add' := by
      intro f g
      apply LinearMap.ext
      intro φ
      simp [add_comm]
    map_smul' := by
      intro c f
      apply LinearMap.ext
      intro φ
      simp }
  map_add' := by
    intro v w
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro φ
    simp [add_comm]
  map_smul' := by
    intro c v
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro φ
    simp

variable (law : smoothLaw e) (T : Triangular e)

theorem weakField_apply (v : L) (f : Functional e Ω) (φ : Test e Ω) :
    weakField law Ω v f φ = -f (testField law Ω v φ) := rfl

theorem weakField_bracket (a b : L) :
    weakField law Ω a * weakField law Ω b - weakField law Ω b * weakField law Ω a =
      weakField law Ω (bracket T a b) := by
  apply LinearMap.ext
  intro f
  apply LinearMap.ext
  intro φ
  simp only [LinearMap.sub_apply,mul_apply_eq_comp,weakField_apply,← testField_bracket law T,
    map_sub,neg_sub,neg_neg]

variable [FiniteDimensional ℝ L]

/-- Every nested commutator is again a single field, with direction
in the corresponding filtration stage. -/
theorem nested_field (Ω : Set G) (n : ℕ) (w : Fin (n+1) → L) :
    ∃ a ∈ T.stage n, nested (weakField law Ω) n w = weakField law Ω a := by
  induction n with
  | zero => exact ⟨w 0,by rw [T.start]; exact Submodule.mem_top,rfl⟩
  | succ n ih =>
    obtain ⟨a,ha,eq⟩ := ih (Fin.tail w)
    exact ⟨bracket T (w 0) a,bracket_raises T law _ ha,by rw [nested,eq,weakField_bracket law T]⟩

theorem central_field (Ω : Set G) : central (weakField law Ω) T.depth := by
  intro x w
  obtain ⟨a,ha,eq⟩ := nested_field law T Ω T.depth w
  rw [T.stop,Submodule.mem_bot] at ha
  rw [eq,ha,map_zero]
  exact Commute.zero_right _

variable [AddCommGroup V] [Module ℝ V]

noncomputable def horizontal (Ω : Set G) (i : V →ₗ[ℝ] L) :
    V →ₗ[ℝ] End ℂ (Functional e Ω) :=
  (weakField law Ω).comp i

theorem central_horizontal (Ω : Set G) (i : V →ₗ[ℝ] L) :
    central (horizontal law Ω i) T.depth :=
  (central_field law T Ω).reindex i

include T in
/-- The order bound is the same on every open set and for every
solution. The order k is zero for homogeneous right hand sides. -/
theorem weak_word_bound {ι κ : Type*} [Finite ι] [Finite κ]
    {b : κ → ℕ} {S : Set (Row ι κ)} (hom : homogeneous b S) (test : injectiveSymbols S) :
    ∃ m, ∀ (Ω : Set G) (i : ι → L) (u : κ → Functional e Ω) (k : ℕ),
      let X := fun j => weakField law Ω (i j)
      (∀ r ∈ S, killed X k (evaluate X u r)) → ∀ a, killed X (k+m) (u a) := by
  obtain ⟨m,hm⟩ := left_identities T.depth hom test
  exact ⟨m,fun Ω i _ _ rhs => hm.inhomogeneous ((central_field law T Ω).reindex i) rhs⟩

end QINilpotent.PaperII.Weak
