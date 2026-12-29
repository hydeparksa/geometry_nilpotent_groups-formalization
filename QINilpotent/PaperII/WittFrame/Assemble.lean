module

public import QINilpotent.PaperII.WittFrame.Tail

/-! Both the matrix system and its Euclidean coordinates are assembled on the same indexing pattern. The cases with two or more spatial indices use the same null pair. -/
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
namespace Tail
variable (h : Tail s a b t S)
include h

theorem pair (p : i ∈ S) (q : j ∈ S) (n : i ≠ j) (z : S = insert i (insert j ∅)) :
    Built s a b t S := by
  let x := plus i j Complex.I
  let y := minus s i j Complex.I
  have g : enlarge x y ⊥ = space S := by
    rw [← space_empty,z]
    exact (h.two p q n).replace _
  have f : Fork s a b x y :=
    ⟨h.plane,(h.two p q n).plane,h.orthogonal.across (g ▸ mem_left _ _ _),
      h.orthogonal.across (g ▸ mem_right _ _ _)⟩
  have u : t ≠ i := by rintro rfl; exact h.free p
  let c := doubleRoot (weight_unit t) (weight_unit i) (weight_orthogonal u)
  refine ⟨Bool,inferInstance,inferInstance,doublePattern,?_,c,?_⟩
  · rw [← g]; exact ⟨f.system⟩
  intro k b d l
  have e : k ≠ i := by rintro rfl; exact d p
  change ⟪weightAx k,plusMinus (weightAx t) (weightAx i) l⟫ = 0
  cases l <;> simp [plusMinus,inner_add_right,inner_sub_right,weight_orthogonal b,
    weight_orthogonal e]

theorem more (p : i ∈ S) (q : j ∈ S) (n : i ≠ j) (z : S = insert i (insert j T))
    (l : Built s (plus i j Complex.I) (minus s i j Complex.I) i T) : Built s a b t S := by
  obtain ⟨J,g,w,d,⟨f⟩,c,e⟩ := l
  have m : T ⊆ S := by rw [z]; intro x b; simp [b]
  have u : t ≠ i := by rintro rfl; exact h.free p
  have r := e t u (fun a => h.free (m a))
  have g := (h.two p q n).replace T
  rw [← z] at g
  have f' : System d s (plus i j Complex.I) (minus s i j Complex.I) (space S) := g ▸ f
  refine ⟨Option J,inferInstance,inferInstance,d.larger,⟨f'.step h.orthogonal⟩,
    c.step (weight_unit t) r,?_⟩
  rintro k b a (_|l)
  · change ⟪weightAx k,weightAx t - weightAx i⟫ = 0
    rw [inner_sub_right,weight_orthogonal b,weight_orthogonal
      (show k ≠ i by rintro rfl; exact a p),sub_zero]
  exact e k (by rintro rfl; exact a p) (fun d => a (m d)) l

end Tail

end QINilpotent.PaperII.Witt
