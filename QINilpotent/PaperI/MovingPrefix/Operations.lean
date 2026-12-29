module

public import QINilpotent.PaperI.MovingPrefix.Basic

/-! Linear combinations of prefixes and the operation of appending one admissible random coordinate. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric
open scoped NNReal

variable {V Z ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup Z] [Module ℝ Z] {τ : Triple V Z} (f : Flag.Frame τ ι)
    {K : Type*} [MeasurableSpace K] (σ : Measure K) (A : K → Module.End ℝ V)

variable [TopologicalSpace K]
variable {f σ A} {s t : WithTop ℚ} {u v : K → ℝ} {a b : ℝ}

variable [FiniteDimensional ℝ V] (c : ∀ x, Continuous (fun k => A k x))

namespace Prefix

omit [FiniteDimensional ℝ V] in
theorem scale (h : Prefix f σ A s u a) (d : ℝ) :
    Prefix f σ A s (fun k => u k * d) (a * d) := by
  refine ⟨h.cont.mul continuous_const,fun w p o ge => ?_⟩
  simp only [mul_right_comm _ d,integral_mul_const,h.factor w p o ge]

include c

theorem append (h : Prefix f σ A s u a) (j : ι) (ge : s ≤ (f.w j : WithTop ℚ))
    (le : s ≤ t) (p : Dual ℝ V) (hp : Readable f t p) :
    Prefix f σ A t (fun k => u k * p (A k (f.e j))) (a * p (f.e j)) := by
  refine ⟨h.cont.mul (p.continuous_of_finiteDimensional.comp (c _)),fun w q o bound => ?_⟩
  have large : ∀ i, s ≤ (f.w (Fin.cons (α := fun _ => ι) j w i) : WithTop ℚ) := by
    intro i
    cases i using Fin.cases
    · exact ge
    · exact le.trans (bound _)
  have he := h.factor _ _ (hp.cons o bound j) large
  simpa only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,mul_assoc] using he

variable [CompactSpace K] [BorelSpace K] [IsProbabilityMeasure σ]

theorem integrable (h : Prefix f σ A s u a) {l : ℕ} (w : Fin l → ι) (p : Fin l → Dual ℝ V) :
    Integrable (fun k => u k * ∏ i, p i (A k (f.e (w i)))) σ := by
  have ct : Continuous (fun k => u k * ∏ i, p i (A k (f.e (w i)))) :=
    h.cont.mul (continuous_finsetProd _ fun i _ =>
      (p i).continuous_of_finiteDimensional.comp (c (f.e (w i))))
  exact ct.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem sub (hu : Prefix f σ A s u a) (hv : Prefix f σ A s v b) :
    Prefix f σ A s (fun k => u k - v k) (a - b) := by
  refine ⟨hu.cont.sub hv.cont,fun w p o ge => ?_⟩
  simp only [sub_mul]
  rw [integral_sub (hu.integrable c w p) (hv.integrable c w p),
    hu.factor w p o ge,hv.factor w p o ge]

theorem sum {J : Type*} [Fintype J] {g : J → K → ℝ} {d : J → ℝ}
    (h : ∀ i, Prefix f σ A s (g i) (d i)) :
    Prefix f σ A s (fun k => ∑ i, g i k) (∑ i, d i) := by
  refine ⟨continuous_finsetSum _ fun i _ => (h i).cont,fun w p o ge => ?_⟩
  simp only [Finset.sum_mul]
  rw [integral_finsetSum _ fun i _ => (h i).integrable c w p]
  exact Finset.sum_congr rfl fun i _ => (h i).factor w p o ge

end Prefix

end QINilpotent.PaperI.Moving
