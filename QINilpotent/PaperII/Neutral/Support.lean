module

public import QINilpotent.PaperII.Neutral.Insert

/-! Chains supported on a subspace, and generation by insertion. -/
@[expose] public section
namespace QINilpotent.PaperII.Neutral
open Module Forms Homology
open scoped ContDiff

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {m n s : ℕ} {x y : L} {M N P : Submodule ℝ L}
    {C : Chain L n} {u : Fin n → L} {p : Fin s → L}

noncomputable def part (M : Submodule ℝ L) (n : ℕ) : Submodule ℝ (Chain L n) :=
  Submodule.span ℝ {C | ∃ u : Fin n → L, (∀ j, u j ∈ M) ∧ C = simple u}

theorem simple_mem (hu : ∀ j, u j ∈ M) : simple u ∈ part M n :=
  Submodule.subset_span ⟨_,hu,rfl⟩

theorem part_le {S : Submodule ℝ (Chain L n)}
    (h : ∀ u : Fin n → L, (∀ j, u j ∈ M) → simple u ∈ S) : part M n ≤ S := by
  apply Submodule.span_le.mpr
  rintro _ ⟨v,hv,rfl⟩
  exact h v hv

theorem part_mono (h : M ≤ N) (n : ℕ) : part M n ≤ part N n :=
  part_le fun _ hu => simple_mem fun j => h (hu j)

variable [FiniteDimensional ℝ L]

theorem part_top (n : ℕ) : part (⊤ : Submodule ℝ L) n = ⊤ := by
  let f := Euler.exteriorEquiv L n
  have h : ⊤ ≤ (part ⊤ n).comap f.toLinearMap := by
    rw [← exteriorPower.ιMulti_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨v,rfl⟩
    change Euler.exteriorEquiv L n _ ∈ part ⊤ n
    rw [Euler.exterior_simple]
    exact simple_mem fun _ => trivial
  apply top_unique
  intro C _
  obtain ⟨u,rfl⟩ := f.surjective C
  exact h (trivial : u ∈ (⊤ : Submodule ℝ _))

theorem part_zero (M : Submodule ℝ L) : part M 0 = ⊤ := by
  rw [← part_top]
  exact le_antisymm (part_mono le_top _) (part_le fun _ _ => simple_mem fun j => j.elim0)

theorem insert_mem (hx : x ∈ M) (hC : C ∈ part M n) : insertAt n x C ∈ part M (n+1) := by
  suffices part M n ≤ (part M (n+1)).comap (insertAt n x) from this hC
  apply part_le
  intro v hv
  change insertAt n x (simple v) ∈ part M (n+1)
  rw [insert_simple]
  apply simple_mem
  intro j
  cases j using Fin.cases with
  | zero => exact hx
  | succ k => exact hv k

theorem part_step {S : Submodule ℝ (Chain L (n+1))}
    (h : ∀ x ∈ M, ∀ C ∈ part M n, insertAt n x C ∈ S) : part M (n+1) ≤ S := by
  apply part_le
  intro v hv
  have t := h (v 0) (hv 0) (simple (Fin.tail v)) (simple_mem fun j => hv j.succ)
  rw [insert_simple,show Matrix.vecCons (v 0) (Fin.tail v) = v from Fin.cons_self_tail v] at t
  exact t

theorem part_generate {S : Submodule ℝ (Chain L (n+1))} {U : Set L}
    (hM : M ≤ Submodule.span ℝ U)
    (h : ∀ x ∈ U, ∀ C ∈ part M n, insertAt n x C ∈ S) : part M (n+1) ≤ S := by
  apply part_step
  intro x hx C hC
  refine Submodule.span_induction (p := fun y _ => insertAt n y C ∈ S)
    (fun y hy => h y hy C hC) ?_ ?_ ?_ (hM hx)
  · rw [insert_zero]
    exact S.zero_mem
  · intro y z _ _ hy hz
    rw [insert_add]
    exact S.add_mem hy hz
  · intro a y _ hy
    rw [insert_scale]
    exact S.smul_mem a hy

omit [FiniteDimensional ℝ L] in
theorem push_part {A : L →L[ℝ] L} (h : ∀ x ∈ M, A x ∈ N) (hC : C ∈ part M n) :
    pushChain A n C ∈ part N n := by
  suffices part M n ≤ (part N n).comap (pushChain A n) from this hC
  exact part_le fun v hv => simple_mem (u := A ∘ v) fun j => h (v j) (hv j)

end QINilpotent.PaperII.Neutral
