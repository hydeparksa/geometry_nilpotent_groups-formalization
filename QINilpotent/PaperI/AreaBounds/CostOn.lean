module

public import QINilpotent.PaperI.AreaBounds.Moment

/-! Dyadic costs on a box, with the supremum taken outside the moment norm. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

variable {X Y : Type*} {B : Set X} {D : Set Y} {u v d : ℝ} {f g : ℕ → X → Hilbert μ}

def CostOn (B : Set X) (d : ℝ) (f : ℕ → X → Hilbert μ) :=
  ∃ K : ℝ≥0∞ → ℝ, Allowance K ∧
    ∀ n : ℕ, ∀ x ∈ B, Bound (fun p => K p*(2^n:ℝ)^d) (f n x)

namespace CostOn

theorem all (h : CostOn B u f) (n : ℕ) {x : X} (hx : x ∈ B) : All (f n x) := by
  obtain ⟨_,_,b⟩ := h
  exact (b n x hx).all

theorem congr (h : CostOn B u f) (eq : ∀ n, ∀ x ∈ B, f n x = g n x) :
    CostOn B u g := by
  obtain ⟨K,hK,b⟩ := h
  exact ⟨K,hK,fun n x hx => (eq n x hx) ▸ b n x hx⟩

theorem comp (h : CostOn B u f) {i : ℕ → Y → X} (hi : ∀ n, MapsTo (i n) D B) :
    CostOn D u (fun n y => f n (i n y)) := by
  obtain ⟨K,hK,b⟩ := h
  exact ⟨K,hK,fun n _ hy => b n _ (hi n hy)⟩

theorem raise (h : CostOn B u f) (hu : u ≤ d) : CostOn B d f := by
  obtain ⟨K,hK,b⟩ := h
  exact ⟨K,hK,fun n x hx => (b n x hx).mono fun p =>
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (one_le_pow₀ (by norm_num)) hu) (hK.nonneg p)⟩

theorem add (h : CostOn B u f) (j : CostOn B u g) :
    CostOn B u (fun n x => f n x + g n x) := by
  obtain ⟨K,hK,b⟩ := h
  obtain ⟨J,hJ,c⟩ := j
  exact ⟨_,hK.add hJ,fun n x hx => ((b n x hx).add (c n x hx)).mono
    fun _ => by rw [add_mul]⟩

theorem sub (h : CostOn B u f) (j : CostOn B u g) :
    CostOn B u (fun n x => f n x - g n x) := by
  obtain ⟨K,hK,b⟩ := h
  obtain ⟨J,hJ,c⟩ := j
  exact ⟨_,hK.add hJ,fun n x hx => ((b n x hx).sub (c n x hx)).mono
    fun _ => by rw [add_mul]⟩

theorem power (h : CostOn B u f) (v : ℝ) :
    CostOn B (u+v) (fun n x => (2^n:ℝ)^v • f n x) := by
  obtain ⟨K,hK,b⟩ := h
  refine ⟨K,hK,fun n x hx => ((b n x hx).scale
    (show 0 ≤ (2^n:ℝ)^v by positivity)).mono fun _ => le_of_eq ?_⟩
  rw [Real.rpow_add (by positivity)]
  ring

theorem shift {G : Type*} [Group G] {S : Action G (Hilbert μ)} (h : CostOn B u f)
    (P : Spatial S) (i : ℕ → X → G) : CostOn B u (fun n x => S.T (i n x) (f n x)) := by
  obtain ⟨K,hK,b⟩ := h
  exact ⟨K,hK,fun n x hx =>
    ⟨P.all _ (b n x hx).all,fun p hp ht => (P.size_eq _ _ p).le.trans ((b n x hx).le _ hp ht)⟩⟩

end CostOn

end QINilpotent.PaperI.Areas
