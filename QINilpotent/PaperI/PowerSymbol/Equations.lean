module

public import QINilpotent.PaperI.PowerSymbol.Marks

/-! The limiting system has three sorts of equations. The last two fix the representative modulo the common kernel and control the full-weight coordinates. -/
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

inductive Test (w : ι → ℚ) (s : κ → ℚ) (τ : Type*) where
  | second (i j : ι) (c : τ)
  | kernel (k : κ)
  | first (i : ι) (k : κ) (hi : w i = 1/2) (hk : s k = 1)

noncomputable def slot (t : Triple U Z) (x : ι → U) (l : Dual ℝ Z) (i j : ι) :
    Dual ℝ U := l.comp ((t.T (x i)).flip (x j))

noncomputable def linearRow (l : Dual ℝ U) : Row ι (κ ⊕ τ) :=
  ∑ k, (l (f.e k) : ℂ) • term [] (.inl k)

noncomputable def leadingRow (x : ι → U) : Test w f.w τ → Row ι (κ ⊕ τ)
  | .second i j c => term [j,i] (.inr c) + linearRow f (slot f.leading x (b.coord c) i j)
  | .kernel k => linearRow f ((f.e.coord k).comp (dismissed f))
  | .first i k _ _ => term [i] (.inl k)

def height : κ ⊕ τ → ℕ := Sum.elim (fun _ => 2) (fun _ => 0)

theorem linear_pure (l : Dual ℝ U) :
    (grading (fun _ : ι => 1) height).pure 2 (linearRow (τ := τ) f l) := by
  intro n
  unfold linearRow
  rw [map_sum]
  have e (k : κ) : (grading (fun _ : ι => 1) (height (κ := κ) (τ := τ))).pure 2
      ((l (f.e k) : ℂ) • term [] (.inl k)) := (term_pure _ _ _ _).smul _
  simp only [fun k => e k n]
  split <;> simp only [Finset.sum_const_zero] 

theorem graded_rows : Graded (fun _ => 1) height (range (leadingRow (w := w) f b x)) := by
  rintro _ ⟨a,rfl⟩
  cases a with
  | second i j c => exact ⟨2,(term_pure (fun _ => 1) (height (κ := κ)) [j,i] (Sum.inr c)).add (linear_pure f _)⟩
  | kernel k => exact ⟨2,linear_pure f _⟩
  | first i k _ _ => exact ⟨3,term_pure (fun _ => 1) (height (τ := τ)) [i] (Sum.inl k)⟩

end QINilpotent.PaperI.Powers
