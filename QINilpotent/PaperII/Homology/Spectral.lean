module

public import QINilpotent.PaperII.Homology.Tuples

/-! Extracting a weight by polynomial interpolation. Only dilation
by two is used to distinguish the integral weights. -/
@[expose] public section
namespace QINilpotent.PaperII.Homology
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Representation Forms Cartan
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem spectral_cut (T : E →ₗ[ℝ] E) (j : ℕ) (s : Finset ℕ) :
    ∃ P : E →ₗ[ℝ] E, (∀ S : Submodule ℝ E, (∀ x ∈ S, T x ∈ S) → ∀ x ∈ S, P x ∈ S) ∧
      ∀ k (f : Dual ℝ E), (∀ x, f (T x) = 2^k * f x) →
        (k = j → ∀ x, f (P x) = f x) ∧ (k ∈ s → k ≠ j → ∀ x, f (P x) = 0) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨LinearMap.id,fun _ _ _ a => a,fun _ _ _ => ⟨fun _ _ => rfl,by simp⟩⟩
  | @insert l s hl ih =>
    obtain ⟨P,hP,p⟩ := ih
    by_cases e : l = j
    · refine ⟨P,hP,fun k f h => ⟨(p k f h).1,fun km kj => ?_⟩⟩
      exact (p k f h).2 ((Finset.mem_insert.mp km).resolve_left (by rw [e]; exact kj)) kj
    have d := sub_ne_zero.mpr
      ((pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective.ne (Ne.symm e))
    let Q := ((2:ℝ)^j - 2^l)⁻¹ • (T.comp P - (2:ℝ)^l • P)
    refine ⟨Q,fun S h x m => S.smul_mem _ (S.sub_mem (h _ (hP S h x m))
      (S.smul_mem _ (hP S h x m))),?_⟩
    intro k f h
    have eq (x) : f (Q x) = ((2:ℝ)^j - 2^l)⁻¹ * ((2^k - 2^l) * f (P x)) := by
      simp only [Q,LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.comp_apply,map_smul,
        map_sub,h,smul_eq_mul,sub_mul]
    constructor
    · rintro rfl x
      rw [eq,← mul_assoc,inv_mul_cancel₀ d,one_mul,(p k f h).1 rfl]
    · intro km kj x
      rw [eq]
      rcases Finset.mem_insert.mp km with rfl | m
      · rw [sub_self,zero_mul,mul_zero]
      rw [(p k f h).2 m kj,mul_zero,mul_zero]

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {n j : ℕ}

omit [FiniteDimensional ℝ V] in
theorem projection_exists (H : Stratified e D i c) (n j : ℕ) :
    ∃ P : Form L n →ₗ[ℝ] Form L n,
      (∀ α, Closed e α → Closed e (P α)) ∧ (∀ α, formWeight e D j (P α)) ∧
      (∀ C : Chain L n, chainWeight e D j C → ∀ α, C (P α) = C α) ∧
      ∀ k v, Tuple e i c k v → ∀ α, P α v = if k = j then α v else 0 := by
  let T : Form L n →ₗ[ℝ] Form L n :=
    (ContinuousAlternatingMap.compContinuousLinearMapCLM (D.linear e 2)).toLinearMap
  obtain ⟨P,s,p⟩ := spectral_cut T j (Finset.range (n*(c+1)+1))
  have g : ∀ k v, Tuple e i c k v → ∀ α, P α v = if k = j then α v else 0 := by
    intro k v h α
    have a := p k (simple v).toLinearMap (fun x => h.scale H (by norm_num) x)
    split
    · exact a.1 ‹_› α
    · exact a.2 (Finset.mem_range.mpr (Nat.lt_succ_of_le h.bound)) ‹_› α
  refine ⟨P,?_,?_,fun C h => (p j C.toLinearMap (h 2 (by norm_num))).1 rfl,g⟩
  · have u : ∀ α ∈ LinearMap.ker (differential H n), T α ∈ LinearMap.ker (differential H n) := by
      intro α ha
      change ce e α = 0 at ha
      change ce e (α.compContinuousLinearMap (D.linear e 2)) = 0
      rw [ce_pull H (H.linear_ad (by norm_num)),ha]
      rfl
    exact fun α h => s _ u α h
  · intro α r hr
    apply tuple_ext H
    intro k v h
    rw [h.scale H hr,smul_apply,g k v h,smul_eq_mul]
    split
    · subst k; rfl
    · rw [mul_zero,mul_zero]

end QINilpotent.PaperII.Homology
