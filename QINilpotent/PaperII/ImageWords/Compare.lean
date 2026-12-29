module

public import QINilpotent.PaperII.ImageWords.Positive

/-! Changing the model of an irreducible highest line by matching lowering words. -/
@[expose] public section
namespace QINilpotent.PaperII.Images
open Module Set

variable {ι V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
variable {r : Rules ι} {a : Peak r V} {b : Peak r W} {v u : V} {w z : W}
variable {l : Dual ℝ V} {B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ} (p : a.Highest l) (q : b.Positive B)

structure Intertwines (a : Peak r V) (b : Peak r W) (f : V →ₗ[ℝ] W) : Prop where
  top : f a.top = b.top
  lower : ∀ i v, f (a.F i v) = b.F i (f v)
  raise : ∀ i v, f (a.E i v) = b.E i (f v)

include p q in
theorem compare (s : a.Spans) : ∃ f : V →ₗ[ℝ] W, Intertwines a b f := by
  choose f h using Linked.total s b
  let g : V →ₗ[ℝ] W :=
    { toFun := f
      map_add' := fun u v => (h _).unique p q ((h u).add (h v))
      map_smul' := fun t u => (h _).unique p q ((h u).scale t) }
  exact ⟨g,(h _).unique p q .start,fun i v => (h _).unique p q ((h v).step i),
    fun i v => (h _).unique p q ((h v).raise i)⟩

theorem Intertwines.surjective {f : V →ₗ[ℝ] W} (h : Intertwines a b f) (s : b.Spans) :
    Function.Surjective f :=
  s f.range ⟨a.top,h.top⟩ (by rintro i _ ⟨v,rfl⟩; exact ⟨_,h.lower i v⟩)

theorem Intertwines.middle {f : V →ₗ[ℝ] W} (h : Intertwines a b f) (i j : ι) (v : V) :
    f (neutral a.F a.E i j v) = neutral b.F b.E i j (f v) := by
  simp only [neutral_apply,map_sub,h.raise,h.lower]

end QINilpotent.PaperII.Images
