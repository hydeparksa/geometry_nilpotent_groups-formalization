module

public import QINilpotent.PaperI.RowCosts.Moment

/-! The contragredient transport on a flow has a finite exponential expansion. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {s : Rows e V} (R : Parallel e s)

omit [FiniteDimensional ℝ V] in
theorem tested_series {A : Module.End ℝ V} {f : ℝ → V}
    (d : ∀ t : ℝ, ∀ l : Dual ℝ V, HasDerivAt (fun s => l (f s)) (l (A (f t))) t)
    {k : ℕ} (stop : ∀ t, (A^k) (f t) = 0) (t : ℝ) (l : Dual ℝ V) :
    l (f t) = ∑ j ∈ Finset.range k, (t^j/j.factorial) • l ((A^j) (f 0)) := by
  induction k generalizing f t with
  | zero =>
    rw [Finset.range_zero,Finset.sum_empty]
    exact (congrArg l (show f t = 0 from stop t)).trans (map_zero _)
  | succ k ih =>
    have hd (t : ℝ) (u : Dual ℝ V) :
        HasDerivAt (fun s => u (A (f s))) (u (A (A (f t)))) t := d t (u.comp A)
    have h (s : ℝ) : (A^k) (A (f s)) = 0 := by
      specialize stop s
      rw [pow_succ] at stop
      exact stop
    have eq (s : ℝ) : HasDerivAt (fun u => l (f u))
        (∑ j ∈ Finset.range k, (s^j/j.factorial) • l ((A^(j+1)) (f 0))) s := by
      have hh := d s l
      rw [ih (f := fun u => A (f u)) hd h s] at hh
      simp only [pow_succ]
      exact hh
    rw [Finset.sum_range_succ']
    simpa only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,one_smul] using!
      primitive_series (a := fun j => l ((A^(j+1)) (f 0))) eq t

noncomputable def rowTerm (s : Rows e V) (x : L) (v : V) (j : ℕ) :=
  (j.factorial : ℝ)⁻¹ • ((-s.s x)^j) v

theorem row_series {x : L} {k : ℕ} (stop : (-s.s x)^k = 0) (v : V) (t : ℝ) :
    R.T (e.exp (t • x))⁻¹ v = ∑ j ∈ Finset.range k, t^j • rowTerm s x v j := by
  apply (evalEquiv ℝ V).injective
  apply LinearMap.ext
  intro l
  have hh := tested_series (A := -s.s x) (f := fun r => R.T (e.exp (r • x))⁻¹ v)
    (R.backward x v) (k := k) (fun _ => by rw [stop]; rfl) t l
  change l _ = l _
  simpa only [map_sum,rowTerm,map_smul,smul_smul,div_eq_mul_inv,zero_smul,e.zero,
    inv_one,map_one,one_apply_eq_self] using hh

end QINilpotent.PaperI.Scaling
