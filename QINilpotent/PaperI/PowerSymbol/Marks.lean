module

public import QINilpotent.PaperI.PowerSymbol.Common

/-! When the leading Hessian is symmetric, only the first kernel remains. Half-weight frequencies detect it modulo the common kernel. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open PaperII.Weak Estimates PaperII.FiniteType

variable {U Z ι κ τ : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup Z] [Module ℝ Z]
    {t : Triple U Z} (f : Flag.Frame t κ)
variable {x : ι → U} {w : ι → ℚ}

structure Marks (f : Flag.Frame t κ) (x : ι → U) (w : ι → ℚ) : Prop where
  spans : Submodule.span ℝ (range x) = ⊤
  layer : ∀ i, x i ∈ f.layer (w i)
  bounds : ∀ i, w i ∈ Icc (1/2 : ℚ) 1

variable {f} (h : Marks f x w) {u : U}
include h

theorem Marks.zero (B : U →ₗ[ℝ] U →ₗ[ℝ] Z) (p : ∀ i j, B (x i) (x j) = 0) : B = 0 :=
  LinearMap.ext_on_range h.spans (fun i => LinearMap.ext_on_range h.spans (p i))

theorem Marks.symmetric (p : ∀ i j, f.leading.T (x i) u (x j) = f.leading.T (x j) u (x i)) :
    u ∈ t.first := by
  rw [← f.first_eq]
  apply h.zero
  intro i j
  have a := f.leading.cyclic u (x i) (x j)
  rw [f.leading.skew (x i),p i j,add_assoc,neg_add_cancel,add_zero] at a
  exact a

theorem Marks.half (p : u ∈ t.first)
    (test : ∀ i j, w i = 1/2 → w j = 1/2 → f.leading.T (x i) u (x j) = 0) :
    u ∈ t.common := by
  rw [← f.common_eq]
  have e : f.leading.T.flip u = 0 := by
    apply h.zero
    intro i j
    change f.leading.T (x i) u (x j) = _
    by_cases a : w i + 1 + w j = 2
    · exact test i j (by linarith [(h.bounds i).1,(h.bounds j).1])
        (by linarith [(h.bounds i).1,(h.bounds j).1])
    rw [f.leading_layers (h.layer i) (f.first_le p) (h.layer j),ite_eq_right a]
  intro y z
  rw [f.leading.skew]
  exact neg_eq_zero.mpr (LinearMap.congr_fun (LinearMap.congr_fun e y) z)

theorem Marks.vanish (p : ∀ i j, f.leading.T (x i) u (x j) = f.leading.T (x j) u (x i))
    (d : dismissed f u = 0)
    (alt : (∀ k, f.w k = 1 → f.e.coord k u = 0) ∨
      ∀ i j, w i = 1/2 → w j = 1/2 → f.leading.T (x i) u (x j) = 0) :
    u = 0 := by
  have s := h.symmetric p
  rcases alt with a | b
  · apply f.e.ext_elem
    intro k
    rw [map_zero,zero_apply]
    by_contra n
    exact n (a k (f.layer_mem.mp (f.first_le s) k n))
  · exact (dismissed_of_mem f (h.half s b)).symm.trans d

end QINilpotent.PaperI.Powers
