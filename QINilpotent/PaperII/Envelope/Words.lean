module

public import QINilpotent.PaperII.Envelope.Rotation

/-! Move the first letter to the end and replace it by its skew
part. After one circuit the word is covered by the skew hypothesis. -/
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

theorem Rules.step (h : Rules G E P φ) (k : Shorter G E P φ n)
    (a : Letter G E P X) (p : ∀ Y ∈ w, Letter G E P Y) (l : w.length < n)
    (z : φ ((w ++ [X-X†]).prod * P) = 0) : φ ((X :: w).prod * P) = 0 := by
  have t := h.pass k a (u := []) (by simp) p (by simpa using l)
  simp only [List.prod_nil,one_mul] at t
  have b := h.stable X a.mem _ (k _ l p)
  rw [map_add,← mul_assoc,mul_assoc w.prod,a.star.symm.eq,← mul_assoc w.prod,t] at b
  rw [List.prod_append,List.prod_singleton,mul_sub,sub_mul,map_sub] at z
  rw [← sub_eq_zero.mp z,← two_smul ℝ] at b
  rw [List.prod_cons,t]
  exact (smul_eq_zero.mp b).resolve_left two_ne_zero

theorem Rules.rotate (h : Rules G E P φ) (k : Shorter G E P φ n)
    (p : ∀ X ∈ u, Letter G E P X) (q : ∀ X ∈ v, Letter G E P X ∧ X† = -X)
    (l : u.length + v.length = n) : φ ((u ++ v).prod * P) = 0 := by
  induction u generalizing v with
  | nil => exact h.skew _ q
  | cons X u ih =>
    have a := p X List.mem_cons_self
    have r (Y) (m : Y ∈ u) := p Y (List.mem_cons_of_mem _ m)
    apply h.step k a (w := u ++ v)
    · intro Z m
      exact (List.mem_append.mp m).elim (r _) (fun t => (q Z t).1)
    · rw [List.length_append]
      rw [List.length_cons] at l
      omega
    rw [List.append_assoc]
    apply ih r
    · intro Z m
      rcases List.mem_append.mp m with t|t
      · exact q _ t
      rw [List.mem_singleton.mp t]
      exact ⟨a.sub a.flip,skew_difference X⟩
    simp only [List.length_append,List.length_cons,List.length_nil] at l ⊢
    omega

theorem Rules.product (h : Rules G E P φ) (w : List (V →L[ℝ] V))
    (p : ∀ X ∈ w, Letter G E P X) : φ (w.prod * P) = 0 := by
  suffices ∀ n, Shorter G E P φ n from this _ w (Nat.lt_succ_self _) p
  intro n
  induction n with
  | zero => exact fun _ l => (Nat.not_lt_zero _ l).elim
  | succ n ih =>
    intro u l t
    rcases (Nat.lt_succ_iff.mp l).eq_or_lt with r|r
    · simpa using h.rotate ih t (v := []) (by simp) (by simpa)
    exact ih _ r t

theorem Rules.power (h : Rules G E P φ) (a : Letter G E P X) (n : ℕ) :
    φ (X^n * P) = 0 := by
  simpa using h.product (List.replicate n X) fun _ m => (List.mem_replicate.mp m).2.symm ▸ a

end QINilpotent.PaperII.Envelope
