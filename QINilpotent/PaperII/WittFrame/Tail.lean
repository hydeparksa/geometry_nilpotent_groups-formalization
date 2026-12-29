module

public import QINilpotent.PaperII.WittFrame.Replace

/-! Induction invariant. The unused spatial indices supply ordinary orthogonal vectors. Weight coordinates outside the active indices stay perpendicular to all simple roots. -/
@[expose] public section
namespace QINilpotent.PaperII.Witt
open Module Set LieAlgebra
open Matrix Serre OrthogonalModel
open scoped RealInnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing
variable {I : Type*} [DecidableEq I] [Fintype I] {s : Signs ℂ I}
    {a b u v w z x y : I → ℂ} {X Y : Matrix I I ℂ} {P Q : Submodule ℂ (I → ℂ)}
    {B : LieSubalgebra ℂ (Matrix I I ℂ)}
variable {i j k t : I} {S T : Finset I}

structure Tail (s : Signs ℂ I) (a b : I → ℂ) (t : I) (S : Finset I) : Prop where
  plane : Plane s a b
  free : t ∉ S
  positive : ∀ i ∈ S, s.ε i = 1
  across : ∀ i ∈ S, Across s a b (axis i)

def Built (s : Signs ℂ I) (a b : I → ℂ) (t : I) (S : Finset I) :=
  ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (d : Pattern J),
    Nonempty (System d s a b (enlarge a b (space S))) ∧
    ∃ c : Roots d (weightAx t), ∀ k, k ≠ t → k ∉ S → ∀ i, ⟪weightAx k,c.α i⟫ = 0

namespace Tail
variable (h : Tail s a b t S)
include h

theorem orthogonal : Orthogonal s a b (space S) :=
  ⟨h.plane,perp_space (fun _ m => (h.across _ m).left),perp_space (fun _ m => (h.across _ m).right)⟩

omit h in
theorem one (h : Tail s a b t {i}) : Built s a b t {i} := by
  let g : Short s a b (axis i) := ⟨h.plane,h.across _ (by simp),
    (axis_square _ _).trans (h.positive _ (by simp))⟩
  refine ⟨Unit,inferInstance,inferInstance,singlePattern,?_,singleRoot (weight_unit t),?_⟩
  · rw [space_one]; exact ⟨g.system⟩
  intro k p _ _
  exact weight_orthogonal p

theorem two (p : i ∈ S) (q : j ∈ S) (n : i ≠ j) : Two s i j Complex.I :=
  ⟨n,by rw [Complex.I_mul_I,h.positive _ p,h.positive _ q,mul_one]⟩

theorem next (p : i ∈ S) (q : j ∈ S) (n : i ≠ j) (b : T ⊆ S) (l : i ∉ T) (r : j ∉ T) :
    Tail s (plus i j Complex.I) (minus s i j Complex.I) i T where
  plane := (h.two p q n).plane
  free := l
  positive k g := h.positive _ (b g)
  across _ g := null_pair_orthogonal _ _ (by rintro rfl; exact l g) (by rintro rfl; exact r g)

end Tail

end QINilpotent.PaperII.Witt
