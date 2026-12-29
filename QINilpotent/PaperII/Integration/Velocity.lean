module

public import QINilpotent.PaperII.Integration.Congruence
public import QINilpotent.Common.RelativeVelocity

/-! Left velocities determine a curve with prescribed initial point.
The uniqueness argument uses the same filtration as existence. -/
@[expose] public section
namespace QINilpotent.PaperII.Integration
open Module Filter Topology Set
open scoped ContDiff

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {c : ℕ} (C : CentralFiltration e c)
    {x y u v : L} {j : ℕ}

omit [IsTopologicalGroup G] in
theorem velocity {f : ℝ → L} {t : ℝ} (law : ContDiff ℝ ∞ e.product)
    (h : HasDerivAt f (e.psi (f t) u) t) :
    e.leftVelocity (fun s => e.exp (f s)) u t := by
  have d := ExpChart.dexp_deriv law h
  rw [ExpChart.dexp_psi law] at d
  exact d

variable {f g : ℝ → G} {t : ℝ}

omit [IsTopologicalGroup G] in
theorem shift {r : ℝ} (h : e.leftVelocity f u (r + t)) :
    e.leftVelocity (fun s => f (r + s)) u t := by
  unfold ExpChart.leftVelocity at h ⊢
  simpa only [one_smul,Function.comp_def] using!
    h.scomp t ((hasDerivAt_id' t).const_add r)

omit [IsTopologicalGroup G] in
theorem map_velocity {N M : Type*} [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
    [NormedAddCommGroup M] [NormedSpace ℝ M] (d : ExpChart N M)
    {π : G →* N} (k : Continuous π) (h : e.leftVelocity f u t) :
    d.leftVelocity (fun s => π (f s)) (e.logHom d π k u) t := by
  have q := (e.logHom d π k).hasFDerivAt.comp_hasDerivAt t h
  simpa only [Function.comp_def,ExpChart.logHom_apply,e.exp.apply_symm_apply,map_mul,map_inv,
    ExpChart.leftVelocity] using! q

include C in
theorem unique [FiniteDimensional ℝ L] {a : ℝ → L} (o : f 0 = g 0)
    (p : ∀ t, e.leftVelocity f (a t) t) (q : ∀ t, e.leftVelocity g (a t) t) (t : ℝ) :
    f t = g t := by
  have r (j : ℕ) (s : ℝ) : e.exp.symm (f s) - e.exp.symm (g s) ∈ C.stage j := by
    induction j generalizing s with
    | zero => rw [C.start]; exact Submodule.mem_top
    | succ j ih =>
      have d := derivative_mem_submodule
        (fun z => ((p z).log C.smooth).fun_sub ((q z).log C.smooth))
        (fun z => psi C (ih z) (a z)) s
      simpa only [o,sub_self,sub_zero] using d
  apply e.exp.symm.injective
  simpa only [C.stop,Submodule.mem_bot,sub_eq_zero] using r c t

end QINilpotent.PaperII.Integration
