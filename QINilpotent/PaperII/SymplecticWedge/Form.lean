module

public import QINilpotent.PaperII.SymplecticWedge.Pair

/-! The alternating sum of the three opposite pairs and its behaviour under diagonal and elementary transformations. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open scoped Submodule

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] {m n s : ℕ} {u v w y z : L} {M N : Submodule ℝ L}
    {C : Chain L n} {p : Fin n → L} {A : L →L[ℝ] L}
    {x a b c d : L} {r t : ℝ} {w₀ : Fin 6 → L}
namespace Bivector

noncomputable def act (p : Fin 6 → L) {n : ℕ} (C : Chain L n) : Chain L (n+2) :=
  pair (p 0) (p 5) C + (-1:ℝ) • pair (p 1) (p 4) C + pair (p 2) (p 3) C

theorem supported (h : ∀ j, w₀ j ∈ M) (l : C ∈ part M n) : act w₀ C ∈ part M (n+2) :=
  Submodule.add_mem _ (Submodule.add_mem _ (mem (h _) (h _) l)
    (Submodule.smul_mem _ _ (mem (h _) (h _) l))) (mem (h _) (h _) l)

theorem push (A : L →L[ℝ] L) (p : Fin 6 → L) (C : Chain L n) :
    pushChain A _ (act p C) = act (A ∘ p) (pushChain A _ C) := by
  rw [act,map_add,map_add,map_smul,natural,natural,natural]; rfl

theorem scalar (p : Fin 6 → L) (r : ℝ) (C : Chain L n) :
    act p (r • C) = r • act p C := by
  simp only [act,pair,map_smul,smul_add,smul_comm (-1:ℝ) r]

def Carries (A : L →L[ℝ] L) (p : Fin 6 → L) (r : ℝ) :=
  ∀ {n : ℕ} (C : Chain L n), act (A ∘ p) C = r • act p C

theorem diagonal {w : Fin 6 → ℝ} (h : ∀ j, A (w₀ j) = w j • w₀ j)
    (p : w 0 * w 5 = r) (q : w 1 * w 4 = r) (s : w 2 * w 3 = r) :
    Carries A w₀ r := by
  intro n C
  simp only [act,Function.comp_apply,h,scale,p,q,s,smul_add,smul_comm (-1:ℝ) r]

theorem first (h : A (w₀ 0) = w₀ 0) (k : A (w₀ 1) = w₀ 1 + t • w₀ 0)
    (a : A (w₀ 2) = w₀ 2) (b : A (w₀ 3) = w₀ 3) (c : A (w₀ 4) = w₀ 4)
    (d : A (w₀ 5) = w₀ 5 + t • w₀ 4) : Carries A w₀ 1 := by
  intro n C
  simp only [act,Function.comp_apply,h,k,a,b,c,d,shear_left,shear_right,one_smul]
  module

theorem second (h : A (w₀ 0) = w₀ 0) (k : A (w₀ 1) = w₀ 1)
    (a : A (w₀ 2) = w₀ 2 + t • w₀ 1) (b : A (w₀ 3) = w₀ 3)
    (c : A (w₀ 4) = w₀ 4 + t • w₀ 3) (d : A (w₀ 5) = w₀ 5) : Carries A w₀ 1 := by
  intro n C
  simp only [act,Function.comp_apply,h,k,a,b,c,d,shear_left,shear_right,one_smul]
  module

theorem third (h : A (w₀ 0) = w₀ 0) (k : A (w₀ 1) = w₀ 1) (a : A (w₀ 2) = w₀ 2)
    (b : A (w₀ 3) = w₀ 3 + t • w₀ 2) (c : A (w₀ 4) = w₀ 4)
    (d : A (w₀ 5) = w₀ 5) : Carries A w₀ 1 := by
  intro n C
  simp only [act,Function.comp_apply,h,k,a,b,c,d,shear_right,self,smul_zero,add_zero,one_smul]

end Bivector

end QINilpotent.PaperII.Higher
