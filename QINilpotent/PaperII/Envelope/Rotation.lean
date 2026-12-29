module

public import QINilpotent.PaperII.Envelope.Letters

/-! Cyclicity at a fixed length, modulo shorter words. Crossing
one letter produces just one commutator. -/
@[expose] public section
namespace QINilpotent.PaperII.Envelope
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace
open FaceOrbit Wall

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {E F : Submodule ℝ V} {P R Z : V →L[ℝ] V}
    {L : Type*} [AddCommGroup L] [Module ℝ L]
    {φ : (V →L[ℝ] V) →ₗ[ℝ] L} {n : ℕ} {u v w : List (V →L[ℝ] V)}

structure Rules (G : Subgroup (V ≃ₗ[ℝ] V)) (E : Submodule ℝ V)
    (P : V →L[ℝ] V) (φ : (V →L[ℝ] V) →ₗ[ℝ] L) : Prop where
  closed : ClosedGroup G
  skew : ∀ w : List (V →L[ℝ] V), (∀ X ∈ w, Letter G E P X ∧ X† = -X) → φ (w.prod * P) = 0
  stable : ∀ X ∈ alg G, ∀ B, φ B = 0 → φ (X*B + B*X†) = 0

def Shorter (G : Subgroup (V ≃ₗ[ℝ] V)) (E : Submodule ℝ V)
    (P : V →L[ℝ] V) (φ : (V →L[ℝ] V) →ₗ[ℝ] L) (n : ℕ) :=
  ∀ w : List (V →L[ℝ] V), w.length < n → (∀ X ∈ w, Letter G E P X) → φ (w.prod * P) = 0

theorem Rules.pass (h : Rules G E P φ) (k : Shorter G E P φ n)
    (a : Letter G E P X) (p : ∀ Y ∈ u, Letter G E P Y)
    (q : ∀ Y ∈ v, Letter G E P Y) (l : u.length + v.length < n) :
    φ (u.prod * X * v.prod * P) = φ (u.prod * v.prod * X * P) := by
  induction v generalizing u with
  | nil => simp
  | cons Y v ih =>
    have b := q Y List.mem_cons_self
    have r (Z) (m : Z ∈ v) := q Z (List.mem_cons_of_mem _ m)
    have z := k (u ++ br X Y :: v) (by simp only [List.length_append,List.length_cons]; exact l)
      (by
        intro Z m
        rcases List.mem_append.mp m with t|t
        · exact p Z t
        rcases List.mem_cons.mp t with e|e
        · rw [e]; exact a.bracket b h.closed
        exact r _ e)
    have s := ih (u := u ++ [Y]) (by
      intro Z m
      rcases List.mem_append.mp m with t|t
      · exact p Z t
      rwa [List.mem_singleton.mp t]) r (by
        simp only [List.length_append,List.length_cons,List.length_nil] at l ⊢
        omega)
    simp only [List.prod_append,List.prod_cons,List.prod_nil,mul_one,mul_assoc] at s
    simp only [List.prod_append,List.prod_cons,br_eq,mul_sub,sub_mul,mul_assoc,map_sub] at z
    simp only [List.prod_cons,mul_assoc]
    exact (sub_eq_zero.mp z).trans s

end QINilpotent.PaperII.Envelope
