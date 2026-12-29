module

public import QINilpotent.PaperII.Neutral.Orientation

/-! Vanishing of the summands in which the first vector is bracketed. -/
@[expose] public section
namespace QINilpotent.PaperII.Neutral
open Module Forms Homology
open scoped ContDiff

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] {m n s : ℕ} {x y : L} {M N P : Submodule ℝ L}
    {C : Chain L n} {u : Fin n → L} {p : Fin s → L}
    {G V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}

def absorbs (e : ExpChart G L) (x : L) (u : Fin n → L) : Prop :=
  ∀ k, e.ad x (u k) ∈ Submodule.span ℝ (u '' {k}ᶜ)

omit [FiniteDimensional ℝ L] in
theorem front_zero {v : Fin (n+1) → L} (h : absorbs e x v) (a : Form L (n+1))
    (k : Fin (n+1)) :
    a (Matrix.vecCons (e.ad x (v k)) (k.removeNth v)) = 0 := by
  let f := (simple (k.removeNth v)).comp a.curryLeft
  have t : Submodule.span ℝ (v '' {k}ᶜ) ≤ LinearMap.ker f.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq (show i ≠ k from hi)
    change a (Matrix.vecCons (v (k.succAbove j)) (k.removeNth v)) = 0
    exact a.map_eq_zero_of_eq _ (i := 0) (j := j.succ) rfl (Fin.succ_ne_zero _).symm
  exact t (h k)

omit [FiniteDimensional ℝ L] [NormedSpace ℝ L] [NormedAddCommGroup L] in
theorem remove_cons (v : Fin (n+1) → L) (x : L) (j : Fin (n+1)) :
    j.succ.removeNth (Matrix.vecCons x v) = Matrix.vecCons x (j.removeNth v) := by
  funext k
  cases k using Fin.cases with
  | zero => simp [Fin.removeNth]
  | succ k => simp [Fin.removeNth]

theorem swap_two (a : Form L (n+2)) (x y : L) (v : Fin n → L) :
    a (Matrix.vecCons x (Matrix.vecCons y v)) = -a (Matrix.vecCons y (Matrix.vecCons x v)) :=
  DFunLike.congr_fun (insert_swap x y (simple v)) a

omit [FiniteDimensional ℝ L] in
theorem first_sum {v : Fin (n+1) → L} (h : absorbs e x v) (a : Form L (n+1)) :
    terms e a (Matrix.vecCons x v) =
    ∑ j : Fin n, ∑ k ≥ j.succ, (-1)^(j.succ.val + k.val) •
      a (Matrix.vecCons (e.ad (v j.castSucc) (v k))
        (k.removeNth (Matrix.vecCons x (j.castSucc.removeNth v)))) := by
  rw [terms,Fin.sum_univ_succ]
  refine (congrArg₂ (· + ·) (Finset.sum_eq_zero ?_) ?_).trans (zero_add _)
  · intro j _
    change (-1 : ℤ)^_ • a (Matrix.vecCons (e.ad x (v j)) (j.removeNth v)) = 0
    rw [front_zero h,smul_zero]
  · simp only [← Fin.succ_castSucc,Matrix.cons_val_succ,remove_cons]

end QINilpotent.PaperII.Neutral
