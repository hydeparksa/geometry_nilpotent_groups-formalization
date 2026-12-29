module

public import QINilpotent.PaperI.FlagInvariant.Pairs

/-! Paper I §6, Theorem th:flag. The space of pairs is given the topology of pointwise convergence. -/
@[expose] public section
namespace QINilpotent.PaperI.Flag
open Module Set

variable {V Z : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup Z] [Module ℝ Z] {t : Triple V Z} {ι : Type*}
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
    [T2Space V] [TopologicalSpace Z]

structure TensorWeights (t : Triple V Z) (U : ℚ → Submodule ℝ V) (p : Triple V Z) : Prop where
  finite : {r | U r ≠ ⊥}.Finite
  bounds : ∀ r, U r ≠ ⊥ → r ∈ Icc (1/2 : ℚ) 1
  splitting : DirectSum.IsInternal U
  full : t.first ≤ U 1
  above : ∀ {r s u : ℚ} {x y z : V}, x ∈ U r → y ∈ U s → z ∈ U u →
    2 < r + s + u → t.T x y z = 0
  leading : ∀ {r s u : ℚ} {x y z : V}, x ∈ U r → y ∈ U s → z ∈ U u →
    p.T x y z = if r + s + u = 2 then t.T x y z else 0
  first : p.first = t.first
  common : p.common = t.common
  original : ∀ r, Fixes (pairs t) (⨆ s ≥ r, U s)
  connected : ∀ r, Fixes (principal p) (⨆ s ≥ r, U s)
  half : Function.Injective (fun x : U (1/2) =>
    fun (y : U (1/2)) (z : U 1) => p.T x.val y.val z.val)

variable [FiniteDimensional ℝ V]

theorem Frame.weights [Finite ι] (f : Frame t ι) : TensorWeights t f.layer f.leading where
  finite := (Set.finite_range f.w).subset (fun _ m => f.supported m)
  bounds r h := by
    obtain ⟨i,rfl⟩ := f.supported h
    exact f.bounds i
  splitting := f.splitting
  full := f.first_le
  above := f.above_two
  leading := f.leading_layers
  first := f.first_eq
  common := f.common_eq
  original r := by rw [← f.high_eq]; exact f.fixes r
  connected r := by rw [← f.high_eq]; exact f.fixes_principal r
  half := f.half_injective

theorem th_flag (t : Triple V Z) :
    ∃ (U : ℚ → Submodule ℝ V) (p : Triple V Z), TensorWeights t U p := by
  obtain ⟨f⟩ := frame t
  exact ⟨f.layer,f.leading,f.weights⟩

end QINilpotent.PaperI.Flag
