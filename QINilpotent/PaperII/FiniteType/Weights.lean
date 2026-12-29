module

public import QINilpotent.PaperII.FiniteType.Operators

/-! Paper II §2, red:module. Degree projections on the module of formal
derivatives. A shift of all generator degrees makes them nonnegative.
Only finite decompositions and the effect of operators on the projections
are needed. -/
@[expose] public section
namespace QINilpotent.PaperII.FiniteType
open Module

variable {ι κ M : Type*} [AddCommGroup M] [Module ℂ M]

/-- Every vector is the sum of its finitely many components. -/
structure Weights (M : Type*) [AddCommGroup M] [Module ℂ M] where
  part : ℕ → End ℂ M
  decompose : ∀ x, ∃ d : ℕ, (∀ n ≥ d, part n x = 0) ∧ ∑ n ∈ Finset.range d, part n x = x

namespace Weights
variable (p : Weights M)

def raises (k : ℕ) (T : End ℂ M) : Prop :=
  ∀ n x, p.part n (T x) = if k ≤ n then T (p.part (n-k) x) else 0

variable {p} {k l : ℕ} {S T : End ℂ M}

theorem raises.mul (hS : p.raises k S) (hT : p.raises l T) : p.raises (k+l) (S*T) := by
  intro n x
  rw [mul_apply_eq_comp,hS]
  by_cases h : k ≤ n
  · rw [ite_eq_left h,hT]
    by_cases h' : k+l ≤ n
    · rw [ite_eq_left h',ite_eq_left (show l ≤ n-k by omega),Nat.sub_sub,mul_apply_eq_comp]
    · rw [ite_eq_right h',ite_eq_right (show ¬ l ≤ n-k by omega),map_zero]
  · rw [ite_eq_right h,ite_eq_right (show ¬ k+l ≤ n by omega)]

theorem raises.sub (hS : p.raises k S) (hT : p.raises k T) : p.raises k (S-T) := by
  intro n x
  rw [LinearMap.sub_apply,map_sub,hS,hT]
  split <;> simp

theorem raises.bracket (hS : p.raises k S) (hT : p.raises l T) :
    p.raises (k+l) (S*T-T*S) :=
  (hS.mul hT).sub (by rw [add_comm]; exact hT.mul hS)

variable (p)

theorem finite_parts (x : M) : (Set.range fun n => p.part n x).Finite := by
  obtain ⟨d,hd,_⟩ := p.decompose x
  apply (((Set.finite_Iio d).image (fun n => p.part n x)).insert 0).subset
  rintro _ ⟨n,rfl⟩
  rcases lt_or_ge n d with h|h
  · exact Or.inr ⟨n,h,rfl⟩
  · exact Or.inl (hd n h)

theorem uniform_bound [FiniteDimensional ℂ M] :
    ∃ d, ∀ n ≥ d, ∀ x, p.part n x = 0 := by
  obtain ⟨s,hs,gen⟩ := Submodule.fg_def.mp (Module.Finite.fg_top (R := ℂ) (M := M))
  choose d hd _ using p.decompose
  obtain ⟨b,hb⟩ := (hs.image d).bddAbove
  refine ⟨b,fun n hn x => ?_⟩
  have inc : (⊤ : Submodule ℂ M) ≤ (p.part n).ker := by
    rw [← gen]
    apply Submodule.span_le.mpr
    exact fun y hy => hd y n ((hb (Set.mem_image_of_mem _ hy)).trans hn)
  exact inc Submodule.mem_top

theorem ext_zero {x : M} (h : ∀ n, p.part n x = 0) : x = 0 := by
  obtain ⟨d,_,sum⟩ := p.decompose x
  simpa only [h,Finset.sum_const_zero] using sum.symm

end Weights

/-- Composition in derivative order, with the leftmost letter acting last. -/
noncomputable def word (X : ι → End ℂ M) (w : List ι) : End ℂ M :=
  (w.map X).prod

theorem word_nil (X : ι → End ℂ M) : word X [] = 1 := rfl

theorem word_cons (X : ι → End ℂ M) (i : ι) (w : List ι) :
    word X (i::w) = X i * word X w := rfl

theorem word_append (X : ι → End ℂ M) (u v : List ι) :
    word X (u++v) = word X u * word X v := by
  simp [word]

variable {X : ι → End ℂ M} {p : Weights M}

theorem word_raises (hx : ∀ i, p.raises 1 (X i)) (w : List ι) :
    p.raises w.length (word X w) := by
  induction w with
  | nil => intro n x; simp [word_nil]
  | cons i w ih =>
    rw [word_cons,List.length_cons,add_comm]
    exact (hx i).mul ih

theorem words_zero [FiniteDimensional ℂ M] (hx : ∀ i, p.raises 1 (X i)) :
    ∃ d, ∀ w : List ι, d ≤ w.length → word X w = 0 := by
  obtain ⟨d,hd⟩ := p.uniform_bound
  refine ⟨d,fun w hw => LinearMap.ext fun x => p.ext_zero fun n => ?_⟩
  rcases lt_or_ge n w.length with h|h
  · rw [word_raises hx w,ite_eq_right h.not_ge]
  · exact hd n (hw.trans h) _

end QINilpotent.PaperII.FiniteType
