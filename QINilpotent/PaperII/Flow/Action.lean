module

public import QINilpotent.PaperII.Flow.Complete

/-! Uniqueness gives the group law for the lifted curves.
Their dependence on space and time is jointly continuous. -/
@[expose] public section
namespace QINilpotent.PaperII.Flow
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {N M E : Type*} [Group N] [MetricSpace N] [IsTopologicalGroup N]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ExpChart N M} {j : E →ₗ[ℝ] M} {D' : Dilations N} {c' : ℕ}
    {π : N →* G} {A : E →ₗ[ℝ] V} {P : G → E} {v : V} {n : N}
    [FiniteDimensional ℝ L] [FiniteDimensional ℝ M]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ E]
    {H : Stratified e D i c} {K : Stratified d D' j c'}
    {Φ : ℝ × N → N}

variable (h : Moves e i d j π P v Φ)

include h

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ E] [IsTopologicalGroup G]
    [IsTopologicalGroup N] in
theorem Moves.cont : Continuous Φ := by
  have a : Continuous (fun p : ℝ × N => (d.exp.symm p.2,p.1)) :=
    (d.exp.symm.continuous.comp continuous_snd).prodMk continuous_fst
  simpa only [Function.comp_def,d.exp.apply_symm_apply,Prod.mk.eta] using!
    d.exp.continuous.comp (h.poly.continuous.comp a)

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ E] [IsTopologicalGroup G]
    [IsTopologicalGroup N] in
theorem Moves.smooth {φ : N → ℝ} (t : ℝ) (p : Weak.smooth d φ) :
    Weak.smooth d (fun n => φ (Φ (t,n))) := by
  have a : ContDiff ℝ ∞ (fun z : M => (z,t)) := contDiff_id.prodMk contDiff_const
  simpa only [Weak.smooth,Function.comp_def,d.exp.apply_symm_apply] using!
    ContDiff.comp p (h.poly.smooth.comp a)

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
theorem Moves.add (K : Stratified d D' j c') (r t : ℝ) (n : N) :
    Φ (r + t,n) = Φ (t,Φ (r,n)) := by
  apply Integration.unique K.central (a := fun s => j (diff e i P (π (Φ (r+s,n))) v))
    (f := fun s => Φ (r+s,n)) (g := fun s => Φ (s,Φ (r,n)))
    (by simp [h.zero]) (fun s => Integration.shift (h.vel (r+s) n)) _ t
  intro s
  have eq : π (Φ (r+s,n)) = π (Φ (s,Φ (r,n))) := by
    rw [h.proj,h.proj,h.proj,e.line,mul_assoc]
  rw [eq]
  exact h.vel s _

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
theorem Moves.back (K : Stratified d D' j c') (t : ℝ) (n : N) :
    Φ (-t,Φ (t,n)) = n := by rw [← h.add K,add_neg_cancel,h.zero]

end QINilpotent.PaperII.Flow
