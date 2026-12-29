module

public import QINilpotent.PaperII.FiniteType.Quotients
public import Mathlib.LinearAlgebra.Trace

/-! Paper II §2, red:module. The last layer is spanned by nested
commutators. Its action vanishes in a scalar fibre by the trace identity.
Quotienting by its images lowers the nilpotence step. -/
@[expose] public section
namespace QINilpotent.PaperII.FiniteType
open Module

variable {ι M : Type*} [AddCommGroup M] [Module ℂ M]

/-- The subscript counts brackets. There is one more letter. -/
noncomputable def nested (X : ι → End ℂ M) : (n : ℕ) → (Fin (n+1) → ι) → End ℂ M
  | 0, w => X (w 0)
  | n+1, w => X (w 0) * nested X n (Fin.tail w) - nested X n (Fin.tail w) * X (w 0)

def central (X : ι → End ℂ M) (n : ℕ) : Prop :=
  ∀ i w, Commute (X i) (nested X n w)

variable {X : ι → End ℂ M} {p : Weights M} {n : ℕ}

theorem nested_cons (i : ι) (w : Fin (n+1) → ι) :
    nested X (n+1) (Fin.cons i w) = X i * nested X n w - nested X n w * X i := by
  rw [nested,Fin.tail_cons,Fin.cons_zero]

theorem central.abelian (h : central X 0) (i j : ι) : Commute (X i) (X j) :=
  h i (fun _ => j)

theorem commute_nested {A : End ℂ M} (h : ∀ i, Commute A (X i)) (n : ℕ)
    (w : Fin (n+1) → ι) : Commute A (nested X n w) := by
  induction n with
  | zero => exact h _
  | succ n ih =>
    rw [nested]
    exact ((h _).mul_right (ih _)).sub_right ((ih _).mul_right (h _))

theorem central.pair (h : central X n) (v w : Fin (n+1) → ι) :
    Commute (nested X n v) (nested X n w) :=
  commute_nested (fun i => (h i v).symm) n w

theorem nested_raises (hx : ∀ i, p.raises 1 (X i)) (n : ℕ) (w : Fin (n+1) → ι) :
    p.raises (n+1) (nested X n w) := by
  induction n with
  | zero => exact hx _
  | succ n ih =>
    rw [nested]
    have h := (hx (w 0)).bracket (ih (Fin.tail w))
    rwa [Nat.add_comm 1] at h

theorem nested_quotient {N : Submodule ℂ M} (s : Stable X N)
    (n : ℕ) (w : Fin (n+1) → ι) (x : M) :
    nested s.quotient n w (N.mkQ x) = N.mkQ (nested X n w x) := by
  induction n generalizing x with
  | zero => exact s.on_mk _ _
  | succ n ih =>
    rw [nested,nested,LinearMap.sub_apply,LinearMap.sub_apply,mul_apply_eq_comp,
      mul_apply_eq_comp,mul_apply_eq_comp,mul_apply_eq_comp,ih,s.on_mk,s.on_mk,ih,map_sub]

theorem central.quotient (h : central X (n+1)) :
    central (images_stable h).quotient n := by
  let N := images (nested X (n+1))
  let s : Stable X N := images_stable h
  intro i w
  apply sub_eq_zero.mp
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := N.mkQ_surjective y
  have eq : N.mkQ (nested X (n+1) (Fin.cons i w) x) = 0 :=
    (Submodule.Quotient.mk_eq_zero N).mpr (mem_images _ _ _)
  rw [← nested_quotient s,nested_cons] at eq
  exact eq

theorem trace_scalar {S T : End ℂ M} [FiniteDimensional ℂ M] [Nontrivial M] {c : ℂ}
    (h : S*T-T*S = c • (1 : End ℂ M)) : c = 0 := by
  have eq := congrArg (LinearMap.trace ℂ M) h
  rw [map_sub,LinearMap.trace_mul_comm,sub_self,map_smul,LinearMap.trace_one,smul_eq_mul] at eq
  exact (mul_eq_zero.mp eq.symm).resolve_right (Nat.cast_ne_zero.mpr finrank_pos.ne')

theorem bracket_scalar (X : ι → End ℂ M) (n : ℕ) : scalarTest X (nested X (n+1)) := by
  intro N hn finite s c hc w
  have : Nontrivial (M ⧸ N) := Submodule.Quotient.nontrivial_iff.mpr hn
  have e : nested s.quotient (n+1) w = c w • (1 : End ℂ (M ⧸ N)) := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := N.mkQ_surjective y
    rw [nested_quotient,hc,LinearMap.smul_apply]
    rfl
  rw [nested] at e
  exact trace_scalar e

end QINilpotent.PaperII.FiniteType
