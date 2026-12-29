module

public import QINilpotent.PaperI.UpperPassive.Form

/-! The two downward inductions on the passive space, using the ambient residual chain intersected with the required spaces. -/
@[expose] public section
namespace QINilpotent.PaperI.Upper
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Ordered
open scoped RealInnerProductSpace

variable {U : Type*} [AddCommGroup U] [Module ℝ U]
    {F : Submodule ℝ U → Submodule ℝ U} {S : Submodule ℝ U} {τ : U →ₗ[ℝ] Dual ℝ U}
variable [FiniteDimensional ℝ U] (h : Passive F S τ) (mono : Monotone F)
    (le : F S ≤ S) (inside : stable F ≤ S) (zero : stable F ≤ orth τ (stable F))
include h mono le inside zero

theorem Passive.stable_orth : stable F ≤ orth τ S := by
  have step (n : ℕ) (hn : stable F ≤ orth τ (S ⊓ chain F n)) : stable F ≤ orth τ S := by
    induction n with
    | zero => simpa [chain_zero] using hn
    | succ n ih =>
      apply ih
      have e := le_inf inside (stable_le F n)
      have hr := h e inf_le_left
      rw [stable_fixed mono] at hr
      apply (hr (hn.trans (orth_mono (sup_le (le_inf inside (stable_le F _)) ?_)))).1
      rw [chain_succ]
      exact le_inf ((mono inf_le_left).trans le) (mono inf_le_right)
  obtain ⟨n,hs⟩ := stabilises mono
  exact step n (by rw [hs n le_rfl,inf_eq_right.mpr inside]; exact zero)

theorem Passive.isotropic : F S ≤ orth τ (F S) := by
  have step (n : ℕ) (hn : F S ⊓ chain F n ≤ orth τ (F S)) : F S ≤ orth τ (F S) := by
    induction n with
    | zero => simpa [chain_zero] using hn
    | succ n ih =>
      apply ih
      have he : F S ⊓ chain F n ≤ S := inf_le_left.trans le
      refine (h he le_rfl ?_).2
      rw [sup_eq_right.mpr inf_le_left]
      apply le_trans _ hn
      rw [chain_succ]
      exact le_inf (mono he) (mono inf_le_right)
  obtain ⟨n,hs⟩ := stabilises mono
  exact step n (by rw [hs n le_rfl]
                   exact inf_le_right.trans ((h.stable_orth mono le inside zero).trans (orth_mono le)))

theorem Passive.gain (skew : ∀ a b, τ a b = -τ b a) : F (S ⊓ orth τ (F S)) ≤ orth τ S := by
  let A := S ⊓ orth τ (F S)
  have he : A ≤ S := inf_le_left
  refine (h he le_rfl ?_).1
  intro x hx
  have hx' := mono he hx
  refine mem_orth.mpr fun y hy => ?_
  obtain ⟨y,hy₀,z,hz,rfl⟩ := Submodule.mem_sup.mp hy
  rw [map_add,mem_orth.mp (h.isotropic mono le inside zero hx') _ hz,add_zero]
  rw [skew,mem_orth.mp hy₀.2 _ hx',neg_zero]

end QINilpotent.PaperI.Upper
