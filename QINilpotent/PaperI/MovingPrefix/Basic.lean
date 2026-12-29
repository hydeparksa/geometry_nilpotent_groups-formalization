module

public import QINilpotent.PaperI.MovingOrdered.Definition

/-! An ordered prefix can be followed by arbitrary higher inputs. Setting the threshold to infinity leaves the last output unrestricted. -/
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

def Readable (s : WithTop ℚ) (p : Dual ℝ V) : Prop :=
  s = ⊤ ∨ ∃ i, p = row f i ∧ (f.w i : WithTop ℚ) ≤ s

structure Prefix (s : WithTop ℚ) (u : K → ℝ) (a : ℝ) : Prop where
  cont : Continuous u
  factor : ∀ {l : ℕ} (w : Fin l → ι) (p : Fin l → Dual ℝ V), OrderedRows f w p →
    (∀ i, s ≤ (f.w (w i) : WithTop ℚ)) →
    (∫ k, u k * ∏ i, p i (A k (f.e (w i))) ∂σ) = a * ∏ i, p i (f.e (w i))

variable {f σ A} {s t : WithTop ℚ} {u v : K → ℝ} {a b : ℝ}

theorem Readable.cons {p : Dual ℝ V} (hp : Readable f t p)
    {l : ℕ} {w : Fin l → ι} {q : Fin l → Dual ℝ V} (h : OrderedRows f w q)
    (ht : ∀ i, t ≤ (f.w (w i) : WithTop ℚ)) (j : ι) :
    OrderedRows f (Fin.cons j w) (Fin.cons p q) := by
  intro i k
  cases k using Fin.cases with
  | zero => intro lt; exact (Fin.not_lt_zero i lt).elim
  | succ k =>
    intro lt
    cases i using Fin.cases with
    | zero =>
      rw [Fin.cons_zero,Fin.cons_succ]
      rcases hp with rfl | ⟨i,rfl,le⟩
      · exact ((WithTop.coe_lt_top _).not_ge (ht k)).elim
      exact ⟨i,rfl,WithTop.coe_le_coe.mp (le.trans (ht k))⟩
    | succ i =>
      rw [Fin.cons_succ,Fin.cons_succ]
      exact h _ _ (Fin.succ_lt_succ_iff.mp lt)

namespace Prefix

theorem value (h : Prefix f σ A s u a) : (∫ k, u k ∂σ) = a := by
  have t := h.factor (l := 0) Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  simpa only [Finset.univ_eq_empty,Finset.prod_empty,mul_one] using t

theorem mono (h : Prefix f σ A s u a) (le : s ≤ t) : Prefix f σ A t u a :=
  ⟨h.cont,fun w p e h₀ => h.factor w p e (fun i => le.trans (h₀ i))⟩

theorem constant (h : OrderMoments f σ A) (s : WithTop ℚ) (a : ℝ) :
    Prefix f σ A s (fun _ => a) a := by
  refine ⟨continuous_const,fun w p o _ => ?_⟩
  rw [integral_const_mul,h w p o]

theorem congr (h : Prefix f σ A s u a) (cv : Continuous v) (he : u =ᵐ[σ] v) (e : a = b) :
    Prefix f σ A s v b := by
  refine ⟨cv,fun w p o ge => ?_⟩
  rw [← e,← h.factor w p o ge]
  exact integral_congr_ae (he.symm.mono fun k hk => congrArg (· * _) hk)

end Prefix

end QINilpotent.PaperI.Moving
