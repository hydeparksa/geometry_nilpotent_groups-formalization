module

public import QINilpotent.PaperI.AreaOscillation.Theorem
public import QINilpotent.PaperI.ListTransfer.Weight

/-! Square and maximal estimates for sequences of Hilbert-space fields. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def Squares (x : ℕ → Hilbert μ) := Square μ (fun n => ⇑(x n))

def Maximal (x : ℕ → Hilbert μ) :=
  ∃ U : Ω → ℝ, PolyMoments μ U ∧ ∀ n, ∀ᵐ ω ∂μ, |x n ω| ≤ U ω

variable {x y : ℕ → Hilbert μ}

namespace Squares

theorem raw (h : Squares x) : Square μ (fun n => ⇑(x n)) := h

theorem all (h : Squares x) (n : ℕ) : All (x n) := h.raw.all n

theorem poly (h : Squares x) (n : ℕ) : PolyMoments μ (x n) := h.raw.poly n

theorem maximal (h : Squares x) : Maximal x := by
  obtain ⟨U,hU,b⟩ := h.raw.majorant
  exact ⟨_,hU.abs,fun n => by simpa only [Finset.sum_singleton,sq_le_sq] using b {n}⟩

theorem zero : Squares (fun _ => (0 : Hilbert μ)) :=
  Square.zero.congr fun _ => (Lp.coeFn_zero _ _ _).symm

theorem abs (h : Squares x) : Squares (fun n => |x n|) :=
  h.raw.abs.congr fun _ => (Lp.coeFn_abs _).symm

theorem add (h : Squares x) (j : Squares y) : Squares (fun n => x n + y n) :=
  (h.raw.add j.raw).congr fun _ => (Lp.coeFn_add _ _).symm

theorem smul (h : Squares x) (a : ℝ) : Squares (fun n => a • x n) :=
  (h.raw.scale a).congr fun _ => (Lp.coeFn_smul a _).symm

theorem neg (h : Squares x) : Squares (fun n => -x n) := by
  simpa only [neg_one_smul] using h.smul (-1)

theorem sub (h : Squares x) (j : Squares y) : Squares (fun n => x n - y n) := by
  simpa only [sub_eq_add_neg] using h.add j.neg

theorem sum {ι : Type*} {f : ι → ℕ → Hilbert μ} (s : Finset ι)
    (h : ∀ i ∈ s, Squares (f i)) : Squares (fun n => ∑ i ∈ s, f i n) :=
  (Square.sum (x := fun i n => ⇑(f i n)) s (fun i hi => (h i hi).raw)).congr
    fun n => (Lp.coeFn_fun_finsetSum s (fun i => f i n)).symm

theorem dominated (h : Squares x) (he : ∀ n, |y n| ≤ x n) : Squares y :=
  h.raw.of_le (fun _ => (Lp.memLp _).aestronglyMeasurable) fun n =>
    (abs_le_ae (he n)).mono fun _ hb => hb.trans (le_abs_self _)

end Squares

end QINilpotent.PaperI.Areas
