module

public import QINilpotent.PaperII.FiniteType.ContactEvaluation

/-! Paper II §2, red:minimal. Uniform truncation for solutions of the
three-layer system in any module for a nilpotent horizontal action. -/
@[expose] public section
namespace QINilpotent.PaperII.FiniteType
open Module

variable {ι κ σ V Z M : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup Z] [Module ℝ Z] [AddCommGroup M] [Module ℝ M]
    [Module ℂ M] [IsScalarTower ℝ ℂ M]

omit [AddCommGroup V] [Module ℝ V] [Module ℝ M] [IsScalarTower ℝ ℂ M] in
theorem nested_comp (X : V → End ℂ M) (e : ι → V) (n : ℕ) (v : Fin (n+1) → ι) :
    nested (fun i => X (e i)) n v = nested X n (e ∘ v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [nested,nested,ih]
    rfl

omit [AddCommGroup V] [Module ℝ V] [Module ℝ M] [IsScalarTower ℝ ℂ M] in
theorem central.reindex {X : V → End ℂ M} {n : ℕ} (h : central X n) (e : ι → V) :
    central (fun i => X (e i)) n := by
  intro i v
  rw [nested_comp]
  exact h _ _

theorem killed.of_basis {X : V →ₗ[ℝ] End ℂ M} {m : ℕ} {u : M}
    (b : Basis ι ℝ V) (h : killed (fun i => X (b i)) m u) : killed X m u := by
  induction m generalizing u with
  | zero =>
    intro w hw
    rw [List.eq_nil_of_length_eq_zero hw]
    exact h [] rfl
  | succ m ih =>
    intro w hw
    induction w using List.reverseRecOn with
    | nil => simp at hw
    | append_singleton w v _ =>
      have len : w.length = m := by simpa using hw
      rw [word_append,mul_apply_eq_comp]
      change word X w (X v u) = 0
      clear hw
      induction v using Frame.extend_basis b with
      | zero => simp
      | add x y hx hy => rw [map_add,LinearMap.add_apply,map_add,hx,hy,zero_add]
      | smul c x hx =>
        rw [map_smul,LinearMap.smul_apply,LinearMap.map_smul_of_tower,hx,smul_zero]
      | base i =>
        apply ih _ w len
        intro v hv
        have eq := h (v++[i]) (by simp [hv])
        rw [word_append,mul_apply_eq_comp] at eq
        exact eq

omit [AddCommGroup V] [Module ℝ V] in
theorem killed.apply {U : Type*} [AddCommGroup U] [Module ℝ U]
    (b : Basis ι ℝ U) (f : U →ₗ[ℝ] M) {X : V → End ℂ M} {m : ℕ}
    (h : ∀ i, killed X m (f (b i))) (v : U) : killed X m (f v) := by
  intro w hw
  have eq : ((word X w).restrictScalars ℝ).comp f = 0 := b.ext fun i => h i _ hw
  exact LinearMap.congr_fun eq v

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ Z]

/-- Every solution, with any values in a space carrying the indicated
operator action, satisfies a word bound independent of the solution. -/
theorem Frame.contact_bound [Finite ι] [Finite κ] [Finite σ] (b : Frame ι κ σ V Z)
    {R : Triple V Z} (h : noCharacters R) (n : ℕ) :
    ∃ m, ∀ (X : V →ₗ[ℝ] End ℂ M), central X n →
      ∀ F : Components V Z M, F.solves R X → ∀ l, killed X m (F.u l) := by
  obtain ⟨m,hm⟩ := left_identities n (b.homogeneous_equations R) (b.injective_symbols h)
  refine ⟨m,fun X step F sol => ?_⟩
  have rows := (b.solves_iff X F R).mp sol
  apply killed.apply b.u F.u
  intro i
  apply killed.of_basis b.v
  intro w hw
  exact hm.vanish (step.reindex b.v) (u := b.read F) rows w hw.ge (.inl i)

theorem contact_bound {R : Triple V Z} (h : noCharacters R) (n : ℕ) :
    ∃ m, ∀ (X : V →ₗ[ℝ] End ℂ M), central X n →
      ∀ F : Components V Z M, F.solves R X → ∀ l, killed X m (F.u l) :=
  Frame.contact_bound ⟨finBasis ℝ V,finBasis ℝ (Dual ℝ V),finBasis ℝ (Dual ℝ Z)⟩ h n

end QINilpotent.PaperII.FiniteType
