module

public import QINilpotent.PaperII.AuditDistance.Neighbourhood

/-! Compactly supported smooth functions have bounded horizontal derivative. Hence they separate points from closed sets in the test distance. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit.Layers
open Module MeasureTheory Measure Filter Topology Set Metric NNReal Weak
open scoped ContDiff

variable {G L V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {W : ℕ → Submodule ℝ L} {c : ℕ}
    (h : Layers e i W c) [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]

include h

omit [FiniteDimensional ℝ L] in
theorem probes (u : Test e univ) : ∃ C : ℝ, 0 < C ∧ Probe e i (fun g => C * u.val g) := by
  obtain ⟨C,c,b⟩ := test_bound h.smooth u i
  refine ⟨C⁻¹,inv_pos.mpr c,continuous_const.mul (test_cont u),fun g v => ?_⟩
  have a := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (field_line h.smooth (test_smooth u) g (i v) t).hasDerivWithinAt)
    (fun _ _ => b _ v) (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ))
  rw [← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr c),inv_mul_le_iff₀ c]
  simpa only [one_smul,zero_smul,e.zero,mul_one,sub_zero,norm_one,Real.norm_eq_abs] using a

theorem interior_ball {x : G} {s : Set G} (m : s ∈ 𝓝 x) :
    ∃ r : ℝ, 0 < r ∧ ∀ y, separation e i x y < r → y ∈ s := by
  obtain ⟨u,n,_,a⟩ := test_bump (e := e) m (subset_univ _)
  obtain ⟨C,c,p⟩ := h.probes u
  refine ⟨C,c,fun y l => ?_⟩
  by_contra miss
  have z : u.val y = 0 := by
    by_contra hn
    exact miss (n (subset_tsupport _ hn))
  have b := (h.bound p x y).trans_lt l
  simp only [a,z,mul_zero,mul_one,sub_zero,abs_of_pos c,lt_self_iff_false] at b

theorem open_iff (s : Set G) :
    IsOpen s ↔ ∀ x ∈ s, ∃ r : ℝ, 0 < r ∧ ∀ y, separation e i x y < r → y ∈ s := by
  refine ⟨fun a _ m => h.interior_ball (a.mem_nhds m),fun b => isOpen_iff_mem_nhds.mpr ?_⟩
  intro x hx
  obtain ⟨r,p,k⟩ := b x hx
  exact (h.small x p).mono k

theorem separates (x y : G) (z : separation e i x y = 0) : x = y := by
  have : T2Space G := e.exp.symm.isEmbedding.t2Space
  by_contra ne
  obtain ⟨r,p,k⟩ := h.interior_ball ((isClosed_singleton (X := G) (x := y)).isOpen_compl.mem_nhds
    (show x ∈ ({y} : Set G)ᶜ from ne))
  exact k y (z.trans_lt p) rfl

end QINilpotent.PaperII.Audit.Layers
