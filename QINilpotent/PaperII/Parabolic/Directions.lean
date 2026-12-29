module

public import QINilpotent.PaperII.Diagram.Conclusion

/-! Prescribe values on the simple roots. A direction
vanishing on J and positive elsewhere picks out the losses in ℕJ. -/
@[expose] public section
namespace QINilpotent.PaperII.Parabolic
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}

theorem prescribe (c : Chamber G D) (v : (T →ₗ[ℝ] ℝ) → ℝ) :
    ∃ H : T, ∀ α ∈ nodes G D, α H = v α := by
  let b := Basis.span (Diagram.independent c)
  let w (a : nodes G D) := v a.val
  obtain ⟨f,e⟩ := (b.constr ℝ w).exists_extend
  obtain ⟨H,rfl⟩ := (Module.evalEquiv ℝ T).surjective f
  refine ⟨H,fun α a => ?_⟩
  have t := (LinearMap.congr_fun e (b ⟨α,a⟩)).trans (b.constr_basis ℝ w ⟨α,a⟩)
  rw [show b ⟨α,a⟩ = _ from Basis.span_apply (Diagram.independent c) ⟨α,a⟩] at t
  exact t

structure Outside (G : Subgroup (V ≃ₗ[ℝ] V)) (D : T) (J : Set (T →ₗ[ℝ] ℝ))
    (H : T) : Prop where
  vanish : ∀ α ∈ J, α H = 0
  unit : ∀ α ∈ nodes G D, α ∉ J → α H = 1

theorem outside (c : Chamber G D) (j : J ⊆ nodes G D) : ∃ H, Outside G D J H := by
  classical
  obtain ⟨H,h⟩ := prescribe c (fun α => if α ∈ J then 0 else 1)
  exact ⟨H,fun _ m => (h _ (j m)).trans (ite_eq_left m),fun _ m n => (h _ m).trans (ite_eq_right n)⟩

omit [FiniteDimensional ℝ V] in
theorem loss_vanish (v : ∀ α ∈ J, α H = 0) (m : ξ ∈ AddSubmonoid.closure J) : ξ H = 0 := by
  induction m using AddSubmonoid.closure_induction with
  | mem α a => exact v _ a
  | zero => rfl
  | add α β _ _ a b => rw [LinearMap.add_apply,a,b,add_zero]

theorem Outside.nonneg (d : Outside G D J H) (a : α ∈ nodes G D) : 0 ≤ α H := by
  by_cases m : α ∈ J
  · exact (d.vanish α m).ge
  rw [d.unit _ a m]
  exact zero_le_one

theorem Outside.exact (d : Outside G D J H) (m : ξ ∈ AddSubmonoid.closure (nodes G D)) :
    0 ≤ ξ H ∧ (ξ H = 0 → ξ ∈ AddSubmonoid.closure J) := by
  induction m using AddSubmonoid.closure_induction with
  | mem α a =>
    refine ⟨d.nonneg a,fun z => AddSubmonoid.subset_closure ?_⟩
    exact of_not_not fun n => zero_ne_one (z.symm.trans (d.unit α a n))
  | zero => exact ⟨le_rfl,fun _ => zero_mem _⟩
  | add α β _ _ a b =>
    rw [LinearMap.add_apply]
    exact ⟨add_nonneg a.1 b.1,fun t =>
      add_mem (a.2 (by linarith [b.1,a.1])) (b.2 (by linarith [a.1,b.1]))⟩

theorem simple_loss (c : Chamber G D) (a : α ∈ positive G D) :
    α ∈ AddSubmonoid.closure (nodes G D) :=
  by_sums c (fun _ m => AddSubmonoid.subset_closure m) (fun _ _ => add_mem) a

end QINilpotent.PaperII.Parabolic
