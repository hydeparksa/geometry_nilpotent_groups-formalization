module

public import QINilpotent.Common.Lower

/-! Terminating exponential series. Integrating once identifies
the left logarithmic differential in an arbitrary central filtration.
The indexing includes step zero. -/
@[expose] public section
namespace QINilpotent

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]

theorem primitive_series {f : ℝ → L} {a : ℕ → L} {n : ℕ}
    (h : ∀ t : ℝ, HasDerivAt f (∑ j ∈ Finset.range n, (t^j/j.factorial) • a j) t)
    (t : ℝ) :
    f t = (∑ j ∈ Finset.range n, (t^(j+1)/(j+1).factorial) • a j) + f 0 := by
  let g (t : ℝ) := ∑ j ∈ Finset.range n, (t^(j+1)/(j+1).factorial) • a j
  have der (s : ℝ) (j : ℕ) :
      HasDerivAt (fun r : ℝ => (r^(j+1)/(j+1).factorial) • a j)
        ((s^j/j.factorial) • a j) s := by
    have d := ((hasDerivAt_pow (j+1) s).div_const ((j+1).factorial : ℝ)).smul_const (a j)
    rw [Nat.succ_sub_one,Nat.factorial_succ,Nat.cast_mul,mul_div_mul_left _
      _ (by positivity : ((j+1 : ℕ) : ℝ) ≠ 0)] at d
    simpa only [Nat.factorial_succ,Nat.cast_mul] using d
  have hz (s : ℝ) : HasDerivAt (fun r => f r - g r) 0 s := by
    have hg : HasDerivAt g (∑ j ∈ Finset.range n, (s^j/j.factorial) • a j) s :=
      HasDerivAt.fun_sum fun j _ => der s j
    simpa only [sub_self] using (h s).fun_sub hg
  have eq := primitive_constant hz t
  have gz : g 0 = 0 := by simp [g]
  simp only [gz,sub_zero,smul_zero,add_zero] at eq
  exact (sub_eq_iff_eq_add.mp eq).trans (add_comm _ _)

theorem flow_series {A : L →L[ℝ] L} {f : ℝ → L}
    (d : ∀ s : ℝ, HasDerivAt f (A (f s)) s) {n : ℕ}
    (stop : ∀ s, (A^n) (f s) = 0) (t : ℝ) :
    f t = ∑ j ∈ Finset.range n, (t^j/j.factorial) • (A^j) (f 0) := by
  induction n generalizing f t with
  | zero =>
    rw [Finset.range_zero,Finset.sum_empty]
    exact stop t
  | succ n ih =>
    have d' (s : ℝ) : HasDerivAt (A ∘ f) (A ((A ∘ f) s)) s :=
      A.hasFDerivAt.comp_hasDerivAt s (d s)
    have h (s : ℝ) : (A^n) ((A ∘ f) s) = 0 := by
      specialize stop s
      rw [pow_succ] at stop
      exact stop
    have eq (s : ℝ) : HasDerivAt f
        (∑ j ∈ Finset.range n, (s^j/j.factorial) • (A^(j+1)) (f 0)) s := by
      simp only [pow_succ]
      have k := d s
      rw [show A (f s) = _ from ih d' h s] at k
      exact k
    rw [Finset.sum_range_succ']
    simpa only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,one_smul] using!
      primitive_series (a := fun j => (A^(j+1)) (f 0)) eq t

namespace CentralFiltration

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {e : ExpChart G L} {c : ℕ} (C : CentralFiltration e c)

include C in
theorem ad_power_zero (x y : L) : ((e.ad x)^c) y = 0 := by
  have h (p : ℕ) : ((e.ad x)^p) y ∈ C.stage p := by
    induction p with
    | zero => rw [C.start]; exact Submodule.mem_top
    | succ p ih => rw [pow_succ']; exact C.lower x ih
  simpa only [C.stop,Submodule.mem_bot] using h c

include C in
theorem Ad_series (x y : L) (t : ℝ) :
    e.Ad (e.exp (t • x)) y = ∑ j ∈ Finset.range c,
      (t^j/j.factorial) • ((e.ad x)^j) y := by
  simpa only [zero_smul,e.zero,e.Ad_one] using
    flow_series (ExpChart.Ad_deriv C.smooth x y) (fun _ => C.ad_power_zero x _) t

include C in
theorem dexp_series (x y : L) :
    e.dexp x y = ∑ j ∈ Finset.range c,
      ((j+1).factorial : ℝ)⁻¹ • ((e.ad (-x))^j) y := by
  have h (s : ℝ) := ExpChart.dexp_variation C.smooth x y s
  simp_rw [C.Ad_series] at h
  simpa only [one_smul,one_pow,one_div,zero_smul,map_zero,add_zero] using
    primitive_series (a := fun j => ((e.ad (-x))^j) y) h 1

end CentralFiltration
end QINilpotent
