module

public import QINilpotent.PaperII.Homology.Realisation

/-! Homogeneous tuples detect forms. The zero vector may always
be put in the first stratum, even when the algebra is trivial. -/
@[expose] public section
namespace QINilpotent.PaperII.Homology
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Representation Forms Cartan
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {n j : ℕ}

def Tuple (e : ExpChart G L) (i : V →ₗ[ℝ] L) (c j : ℕ) (v : Fin n → L) : Prop :=
  ∃ d : Fin n → ℕ, (∀ a, d a ≤ c ∧ v a ∈ stratum e i (d a)) ∧ j = ∑ a, (d a + 1)

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] in
theorem Tuple.bound {v : Fin n → L} (h : Tuple e i c j v) : j ≤ n * (c+1) := by
  obtain ⟨d,h,rfl⟩ := h
  calc
    _ ≤ ∑ _ : Fin n, (c+1) := Finset.sum_le_sum fun a _ => Nat.add_le_add_right (h a).1 1
    _ = _ := by simp

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] in
theorem tuple_ext (H : Stratified e D i c) {α β : Form L n}
    (h : ∀ j v, Tuple e i c j v → α v = β v) : α = β := by
  have t (s : Finset (Fin n)) (v : Fin n → L)
      (hv : ∀ a ∉ s, ∃ d ≤ c, v a ∈ stratum e i d) : α v = β v := by
    induction s using Finset.induction_on generalizing v with
    | empty =>
      obtain ⟨d,hd⟩ := Classical.axiomOfChoice (fun a => hv a (Finset.notMem_empty _))
      exact h _ _ ⟨d,hd,rfl⟩
    | @insert b s hb ih =>
      have u (x : L) : α (Function.update v b x) = β (Function.update v b x) := by
        induction x using H.layer_induction with
        | zero => rw [α.map_update_zero,β.map_update_zero]
        | add x y f g => rw [α.map_update_add,β.map_update_add,f,g]
        | mem d x hx =>
          apply ih
          intro a ha
          by_cases eq : a = b
          · subst a
            rw [Function.update_self]
            rcases le_total d c with m | m
            · exact ⟨d,m,hx⟩
            rw [H.higher_zero m,Submodule.mem_bot] at hx
            exact ⟨0,Nat.zero_le _,hx ▸ Submodule.zero_mem _⟩
          rw [Function.update_of_ne eq]
          exact hv a (by simp [eq,ha])
      simpa only [Function.update_eq_self] using u (v b)
  exact ContinuousAlternatingMap.ext fun v => t Finset.univ v (by simp)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ L] in
theorem Tuple.scale {v : Fin n → L} (h : Tuple e i c j v) (H : Stratified e D i c)
    {r : ℝ} (hr : 0 < r) (α : Form L n) :
    α.compContinuousLinearMap (D.linear e r) v = r^j * α v := by
  obtain ⟨d,h,rfl⟩ := h
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have eq : D.linear e r ∘ v = fun a => r^(d a+1) • v a :=
    funext fun a => H.weight (h a).2 hr
  rw [eq]
  have b := α.toAlternatingMap.map_smul_univ (fun a => r^(d a+1)) v
  rwa [Finset.prod_pow_eq_pow_sum,smul_eq_mul] at b

end QINilpotent.PaperII.Homology
