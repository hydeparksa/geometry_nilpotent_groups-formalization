module

public import QINilpotent.PaperII.FiniteType.Rows

/-! Paper II §2, red:module. Weighted homogeneous rows. Each horizontal
derivative has degree one. The degree of an undifferentiated unknown
is specified by the function b. -/
@[expose] public section
namespace QINilpotent.PaperII.FiniteType
open Module

variable {ι κ M : Type*} [AddCommGroup M] [Module ℂ M]

def Weights.pure (p : Weights M) (d : ℕ) (x : M) : Prop :=
  ∀ n, p.part n x = if n = d then x else 0

namespace Weights
variable {p : Weights M} {d k : ℕ} {x y : M}

theorem pure.at_degree (h : p.pure d x) : p.part d x = x := by
  rw [h d,ite_eq_left rfl]

theorem pure.zero (p : Weights M) (d : ℕ) : p.pure d 0 := by
  intro n
  simp

theorem pure.add (hx : p.pure d x) (hy : p.pure d y) : p.pure d (x+y) := by
  intro n
  rw [map_add,hx n,hy n]
  split <;> simp

theorem pure.smul (hx : p.pure d x) (c : ℂ) : p.pure d (c • x) := by
  intro n
  rw [map_smul,hx n]
  split <;> simp

theorem pure.sub (hx : p.pure d x) (hy : p.pure d y) : p.pure d (x-y) := by
  intro n
  rw [map_sub,hx n,hy n]
  split <;> simp

theorem raises.pure {T : End ℂ M} (h : p.raises k T) (hx : p.pure d x) :
    p.pure (k+d) (T x) := by
  intro n
  rw [h n,hx]
  split_ifs <;> first | rfl | omega | exact map_zero _

end Weights

noncomputable def component (b : κ → ℕ) (n : ℕ) : End ℂ (Row ι κ) :=
  Finsupp.linearCombination ℂ (fun t => if n = t.1.length + b t.2 then term t.1 t.2 else 0)

theorem component_term (b : κ → ℕ) (n : ℕ) (w : List ι) (a : κ) :
    component b n (term w a) = if n = w.length + b a then term w a else 0 := by
  rw [component,term,Finsupp.linearCombination_single,one_smul]
  rfl

theorem component_sum (b : κ → ℕ) (r : Row ι κ) :
    ∃ d, ∀ n ≥ d, component b n r = 0 ∧ ∑ i ∈ Finset.range n, component b i r = r := by
  induction r using row_induction with
  | zero => exact ⟨0,fun _ _ => by simp⟩
  | add x y hx hy =>
    obtain ⟨d,hx⟩ := hx
    obtain ⟨e,hy⟩ := hy
    refine ⟨max d e,fun n hn => ?_⟩
    obtain ⟨x₀,xs⟩ := hx n ((le_max_left _ _).trans hn)
    obtain ⟨y₀,ys⟩ := hy n ((le_max_right _ _).trans hn)
    simp only [map_add,x₀,y₀,add_zero,Finset.sum_add_distrib,xs,ys,and_self]
  | mul c w a =>
    refine ⟨w.length + b a + 1,fun n hn => ?_⟩
    have lt : w.length + b a < n := hn
    constructor
    · rw [map_smul,component_term,ite_eq_right lt.ne',smul_zero]
    · rw [Finset.sum_congr rfl (fun i (_ : i ∈ Finset.range n) =>
        (component b i).map_smul c (term w a)),← Finset.smul_sum]
      simp only [component_term,Finset.sum_ite_eq',Finset.mem_range,ite_eq_left lt]

noncomputable def rowWeights (b : κ → ℕ) : Weights (Row ι κ) where
  part := component b
  decompose r := by
    obtain ⟨d,hd⟩ := component_sum b r
    exact ⟨d,fun n hn => (hd n hn).1,(hd d le_rfl).2⟩

theorem pure_term (b : κ → ℕ) (w : List ι) (a : κ) :
    (rowWeights b).pure (w.length + b a) (term w a) :=
  fun n => component_term b n w a

theorem prepend_raises (b : κ → ℕ) (i : ι) :
    (rowWeights b).raises 1 (prepend i) := by
  intro n r
  change component b n (prepend i r) = if 1 ≤ n then prepend i (component b (n-1) r) else 0
  induction r using row_induction with
  | zero => simp
  | add x y hx hy =>
    rw [map_add,map_add,map_add,hx,hy]
    split <;> simp
  | mul c w a =>
    rw [map_smul,map_smul,map_smul,prepend_term,component_term,component_term,List.length_cons]
    split_ifs <;> first | omega | simp [prepend_term]

def homogeneous (b : κ → ℕ) (S : Set (Row ι κ)) : Prop :=
  ∀ r ∈ S, ∃ d, (rowWeights b).pure d r

end QINilpotent.PaperII.FiniteType
