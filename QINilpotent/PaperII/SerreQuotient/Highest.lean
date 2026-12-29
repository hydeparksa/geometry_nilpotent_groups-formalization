module

public import QINilpotent.PaperII.SerreHighest.String

/-! The hypotheses on the receiving algebra in split:root. We use H = [lowering, raising], so the highest vector has non-positive labels. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra
open LieAlgebra.SemiDirectSum

variable {K ι L M : Type*} [Field K] [LieRing L] [LieAlgebra K L] [LieRing M] [LieAlgebra K M]
    [DecidableEq ι] {A : Datum ι} {o : ι} {i j : Node o} {u v : Positive K A}
    {s : Chevalley K (A.base o) L} {τ : L →ₗ⁅K⁆ LieDerivation K M M}
attribute [local instance 100] LieRing.ofAssociativeRing

structure Highest (A : Datum ι) (o : ι) (s : Chevalley K (A.base o) L)
    (τ : L →ₗ⁅K⁆ LieDerivation K M M) where
  one : Submodule K M
  x : M
  mem : x ∈ one
  ne : x ≠ 0
  stable : ∀ a, ∀ y ∈ one, τ a y ∈ one
  simple : ∀ P : Submodule K M, P ≤ one → (∀ a, ∀ y ∈ P, τ a y ∈ P) → P ≠ ⊥ → one ≤ P
  generates : LieSubalgebra.lieSpan K M (one : Set M) = ⊤
  top : ∀ i, τ (s.Y i) x = 0
  label : ∀ i, τ (s.H i) x = -(A.bond i.val o : K) • x
  row : ∀ i, iter x (A.bond o i.val) (τ (s.X i) x) = 0

namespace Highest
variable (B : Highest A o s τ)

def representation (τ : L →ₗ⁅K⁆ LieDerivation K M M) := (LieDerivation.toLinearMapLieHom K M).comp τ

theorem simple_one (g : s.generated = ⊤) :
    (s.map (representation τ)).Simple B.one where
  stable := ⟨fun i => B.stable (s.X i),fun i => B.stable (s.Y i)⟩
  minimal N m h := B.simple N m (s.invariant _ (ρ := representation τ) g
    ⟨fun _ => rfl,fun _ => rfl⟩ h)

theorem column [Fintype ι] [CharZero K] (p : PositiveDatum (A.base o))
    (g : s.generated = ⊤) (i : Node o) :
    ((τ (s.X i)).toLinearMap ^ (A.bond i.val o + 1)) B.x = 0 := by
  let t := s.map (representation τ)
  let wt : Node o → K := fun j => -(A.bond j.val o : K)
  have e : B.x ∈ t.eig wt 0 := t.mem_origin.mpr B.label
  exact t.simple_string p (B.simple_one g) B.mem e (i := i) rfl B.top

end Highest

end QINilpotent.PaperII.Serre
