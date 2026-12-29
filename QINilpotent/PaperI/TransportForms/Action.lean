module

public import QINilpotent.PaperI.TransportForms.Frame

/-! Passive forms and their radicals. All arguments here use the infinitesimal action alone. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Detection Scaling Measure Geometry
open Estimates Transfer Areas Powers Traces

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
variable {L : Type*} {ρ : L → Module.End ℝ U}

def Stable (ρ : L → Module.End ℝ U) (B : Submodule ℝ U) :=
  ∀ a v, v ∈ B → ρ a v ∈ B

structure Compatible (T : Triple U ℝ) (ρ : L → Module.End ℝ U) : Prop where
  invariant : ∀ a x y z,
    T.T (ρ a x) y z + T.T x (ρ a y) z + T.T x y (ρ a z) = 0
  nilpotent : ∃ k, ∀ l : List L, k ≤ l.length → (l.map ρ).prod = 0

theorem passive_symm {s : U} (hs : s ∈ T.first) (x y : U) : T.T x y s = T.T y x s := by
  have h := T.cyclic x y s
  rw [T.mem_first.mp hs,T.skew y s x,add_zero,← sub_eq_add_neg,sub_eq_zero] at h
  exact h

theorem passive_left {s r : U} (hs : s ∈ T.first) (hr : r ∈ radical T) (x : U) :
    T.T r x s = 0 := hr x s hs

theorem passive_right {s r : U} (hs : s ∈ T.first) (hr : r ∈ radical T) (x : U) :
    T.T x r s = 0 := (passive_symm hs x r).trans (passive_left hs hr x)

def Definite (T : Triple U ℝ) (d : U) :=
  d ∈ T.first ∧ ∀ x ∉ radical T, 0 < T.T x x d

theorem Definite.vanish {d : U} (h : Definite T d) (x : U) :
    T.T x x d = 0 ↔ x ∈ radical T :=
  ⟨fun hx => of_not_not fun h' => (h.2 x h').ne' hx, fun hx => passive_left h.1 hx _⟩

namespace Compatible

variable (h : Compatible T ρ)
include h

theorem first : Stable ρ T.first := by
  intro a v hv
  apply T.mem_first.mpr
  intro x y
  simpa only [T.mem_first.mp hv,add_zero] using h.invariant a v x y

theorem regular : Stable ρ (radical T) := by
  intro a v hv x y hy
  simpa only [passive_left hy hv,passive_left (h.first a _ hy) hv,add_zero] using
    h.invariant a v x y

theorem common : Stable ρ T.common := by
  intro a v hv
  apply T.mem_common.mpr
  intro x y
  simpa only [T.mem_common.mp hv,zero_add] using h.invariant a x y v

theorem single (a : L) : IsNilpotent (ρ a) := by
  obtain ⟨k,hk⟩ := h.nilpotent
  refine ⟨k,?_⟩
  simpa using hk (List.replicate k a) (by simp)

end Compatible

end QINilpotent.PaperI.Transport
