module

public import QINilpotent.PaperII.Strings.Commutators

/-! The commutator rules needed for comparing highest lines. A neutral operator may mix the lowerings. -/
@[expose] public section
namespace QINilpotent.PaperII.Images
open Module Set

variable {ι V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

structure Rules (ι : Type*) where
  mark : ι → ι → ℝ
  scale : ι → ι → ι → ℝ
  index : ι → ι → ι → ι

def neutral (F E : ι → End ℝ V) (i j : ι) : End ℝ V := (E i).comp (F j) - (F j).comp (E i)

theorem neutral_apply (F E : ι → End ℝ V) (i j : ι) (v : V) :
    neutral F E i j v = E i (F j v) - F j (E i v) := rfl

structure Peak (r : Rules ι) (V : Type*) [AddCommGroup V] [Module ℝ V] where
  F : ι → End ℝ V
  E : ι → End ℝ V
  top : V
  killed : ∀ i, E i top = 0
  marked : ∀ i j, neutral F E i j top = r.mark i j • top
  move : ∀ i j k v, neutral F E i j (F k v) =
    F k (neutral F E i j v) + r.scale i j k • F (r.index i j k) v

variable {r : Rules ι} (a : Peak r V) (b : Peak r W)

def Peak.Spans : Prop :=
  ∀ P : Submodule ℝ V, a.top ∈ P → (∀ i v, v ∈ P → a.F i v ∈ P) → ∀ v, v ∈ P

def Peak.Highest (l : Dual ℝ V) : Prop := l a.top = 1 ∧ ∀ i v, l (a.F i v) = 0

def Peak.Positive (B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) : Prop :=
  (∀ w, B w w = 0 → w = 0) ∧ (∀ y z, B y z = B z y) ∧
    ∀ i y z, B y (b.F i z) = B (b.E i y) z

inductive Linked : V → W → Prop
  | start : Linked a.top b.top
  | zero : Linked 0 0
  | add {v w y z} : Linked v y → Linked w z → Linked (v+w) (y+z)
  | scale {v w} (t : ℝ) : Linked v w → Linked (t • v) (t • w)
  | step {v w} (i : ι) : Linked v w → Linked (a.F i v) (b.F i w)

end QINilpotent.PaperII.Images
