module

public import QINilpotent.PaperI.PowerSymbol.Equations

/-! A real projection of a complex solution can be read in the original horizontal vector space. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open PaperII.Weak Estimates PaperII.FiniteType

variable {U Z ι κ τ : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup Z] [Module ℝ Z]
    {t : Triple U Z} (f : Flag.Frame t κ)
variable {x : ι → U} {w : ι → ℚ}
variable (b : Basis τ ℝ Z) [Fintype κ]

noncomputable def vector (u : κ ⊕ τ → ℂ) (p : Dual ℝ ℂ) : U :=
  ∑ k, p (u (.inl k)) • f.e k

theorem coord_vector (u : κ ⊕ τ → ℂ) (p : Dual ℝ ℂ) (k : κ) :
    f.e.coord k (vector f u p) = p (u (.inl k)) :=
  congrFun (f.e.repr_sum_self (fun j => p (u (.inl j)))) k

theorem linear_symbol (χ : ι → ℂ) (u : κ ⊕ τ → ℂ) (l : Dual ℝ U) (p : Dual ℝ ℂ) :
    p (symbol χ u (linearRow f l)) = l (vector f u p) := by
  simp only [linearRow,map_sum,map_smul,symbol_term,List.map_nil,List.prod_nil,one_mul,
    vector]
  simp only [Complex.coe_smul,map_smul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

variable {f b} {χ : ι → ℂ} {u : κ ⊕ τ → ℂ}
  (h : ∀ a : Test w f.w τ, symbol χ u (leadingRow f b x a) = 0)
include h

theorem symbol_second (p : Dual ℝ ℂ) (i j : ι) (c : τ) :
    p (χ j * χ i * u (.inr c)) + b.coord c (f.leading.T (x i) (vector f u p) (x j)) = 0 := by
  have E := congrArg p (h (.second i j c))
  simp only [leadingRow,map_add,symbol_term,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,linear_symbol,map_zero] at E
  exact E

theorem symbol_symmetric (p : Dual ℝ ℂ) (i j : ι) :
    f.leading.T (x i) (vector f u p) (x j) = f.leading.T (x j) (vector f u p) (x i) := by
  apply b.ext_elem
  intro c
  have s := symbol_second h p i j c
  rw [mul_comm (χ j)] at s
  exact add_left_cancel (s.trans (symbol_second h p j i c).symm)

theorem symbol_kernel (p : Dual ℝ ℂ) : dismissed f (vector f u p) = 0 := by
  apply f.e.ext_elem
  intro k
  have s := congrArg p (h (.kernel k))
  rw [leadingRow,linear_symbol,map_zero] at s
  rw [map_zero,zero_apply]
  exact s

end QINilpotent.PaperI.Powers
