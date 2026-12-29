module

public import QINilpotent.PaperII.SerreRoots.Discrete

/-! Sums of prescribed multidegrees and the ordinary layers of the presentation. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra
open scoped RealInnerProductSpace

variable {K ι L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    {i j k : ι} {x y z : L} {n m : ℕ} {a b : ℤ}
    {A : Datum ι}
    {u v w : Positive K A} {D : LieDerivation K (Positive K A) (Positive K A)}
    [DecidableEq ι] {d e f : ι → ℤ}
variable {o : ι} {p q : (ι → ℤ) → Prop}

noncomputable def block (K : Type*) [Field K] (A : Datum ι) (p : (ι → ℤ) → Prop) :=
  ⨆ d : {d // p d}, slice K A d.val

theorem mem_block (hp : p d) (hu : u ∈ slice K A d) : u ∈ block K A p :=
  Submodule.mem_iSup_of_mem (⟨d,hp⟩ : {d // p d}) hu

theorem block_induction (P : Positive K A → Prop) (h : u ∈ block K A p)
    (m : ∀ d, p d → ∀ x ∈ slice K A d, P x)
    (z : P 0) (t : ∀ x y, P x → P y → P (x+y)) : P u :=
  Submodule.iSup_induction _ (motive := P) h (fun d => m d.val d.property) z t

theorem block_le {N : Submodule K (Positive K A)}
    (h : ∀ d, p d → slice K A d ≤ N) : block K A p ≤ N :=
  iSup_le (fun d => h d.val d.property)

theorem block_mono (h : ∀ d, p d → q d) : block K A p ≤ block K A q :=
  block_le (fun d t _ => mem_block (h d t))

theorem block_support (K : Type*) [Field K] (A : Datum ι) (p : (ι → ℤ) → Prop) :
    block K A p = block K A (fun d => p d ∧ slice K A d ≠ ⊥) := by
  refine le_antisymm (block_le ?_) (block_mono (fun _ t => t.1))
  intro d h
  by_cases k : slice K A d = ⊥
  · rw [k]; exact bot_le
  exact fun _ => mem_block ⟨h,k⟩

noncomputable abbrev layer (K : Type*) [Field K] (A : Datum ι) (o : ι) (a : ℤ) :=
  block K A (fun d => d o = a)

theorem layer_mem (h : u ∈ slice K A d) : u ∈ layer K A o (d o) := mem_block rfl h

theorem Realisation.finite_layer {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fintype ι] (R : Realisation V A o) (K : Type*) [Field K] [CharZero K]
    (h : R.Independent) (n : ℤ) : FiniteDimensional K (layer K A o n) := by
  unfold layer
  rw [block_support]
  have := (R.finite_support K h n).to_subtype
  exact Submodule.finiteDimensional_iSup _

end QINilpotent.PaperII.Serre
