module

public import QINilpotent.PaperII.Euler.Exterior
public import QINilpotent.PaperII.Homology.Exact
public import QINilpotent.PaperII.Forms.Contraction

/-! Paper II §12, mult:neutral. On chains, insertion in the
first slot is dual to currying an alternating form. -/
@[expose] public section
namespace QINilpotent.PaperII.Neutral
open Module Forms Homology
open scoped ContDiff

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] {m n s : ℕ} {x y : L} {M N P : Submodule ℝ L}
    {C : Chain L n} {u : Fin n → L} {p : Fin s → L}

noncomputable def insertAt (n : ℕ) (x : L) : Chain L n →ₗ[ℝ] Chain L (n+1) where
  toFun C := LinearMap.toContinuousLinearMap {
    toFun := fun a : Form L (n+1) => C (a.curryLeft x)
    map_add' := fun a b => map_add C (a.curryLeft x) (b.curryLeft x)
    map_smul' := fun r a => map_smul C r (a.curryLeft x) }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem insert_apply (x : L) (C : Chain L n) (a : Form L (n+1)) :
    insertAt n x C a = C (a.curryLeft x) := rfl

theorem insert_add (x y : L) (C : Chain L n) :
    insertAt n (x+y) C = insertAt n x C + insertAt n y C := by
  apply ContinuousLinearMap.ext
  intro a
  rw [insert_apply,map_add,map_add]
  rfl

theorem insert_zero (C : Chain L n) : insertAt n (0 : L) C = 0 := by
  apply ContinuousLinearMap.ext
  intro a
  rw [insert_apply,map_zero,map_zero]
  rfl

theorem insert_scale (r : ℝ) (x : L) (C : Chain L n) :
    insertAt n (r • x) C = r • insertAt n x C := by
  apply ContinuousLinearMap.ext
  intro a
  rw [insert_apply,map_smul,map_smul]
  rfl

theorem insert_simple (x : L) (u : Fin n → L) :
    insertAt n x (simple u) = simple (Matrix.vecCons x u) := rfl

theorem insert_twice (x : L) (C : Chain L n) :
    insertAt (n+1) x (insertAt n x C) = 0 := by
  apply ContinuousLinearMap.ext
  intro a
  rw [insert_apply,insert_apply,ContinuousAlternatingMap.curryLeft_same,
    map_zero]
  rfl

theorem insert_swap (x y : L) (C : Chain L n) :
    insertAt (n+1) x (insertAt n y C) = -insertAt (n+1) y (insertAt n x C) := by
  have t := insert_twice (x+y) C
  rw [insert_add,insert_add,map_add,map_add,insert_twice,insert_twice,zero_add,add_zero] at t
  apply ContinuousLinearMap.ext
  intro a
  change _ = -((insertAt (n+1) y (insertAt n x C)) a)
  exact eq_neg_of_add_eq_zero_left (DFunLike.congr_fun t a)

theorem push_insert (A : L →L[ℝ] L) (x : L) (C : Chain L n) :
    pushChain A _ (insertAt n x C) = insertAt n (A x) (pushChain A _ C) := by
  apply ContinuousLinearMap.ext
  intro a
  rw [Homology.push_apply,insert_apply,insert_apply,Homology.push_apply]
  congr 1
  apply ContinuousAlternatingMap.ext
  intro v
  rw [ContinuousAlternatingMap.curryLeft_apply_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.curryLeft_apply_apply]
  congr 1
  funext j
  cases j using Fin.cases <;> simp

end QINilpotent.PaperII.Neutral
