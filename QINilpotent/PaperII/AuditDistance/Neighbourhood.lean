module

public import QINilpotent.PaperII.AuditDistance.Invariant

/-! By Baire, the distance is bounded on a neighbourhood. Contracting that neighbourhood shows that its balls contain ordinary neighbourhoods. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit.Layers
open Module MeasureTheory Measure Filter Topology Set Metric NNReal Weak
open scoped ContDiff

variable {G L V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {W : ℕ → Submodule ℝ L} {c : ℕ}
    (h : Layers e i W c) [FiniteDimensional ℝ L]

include h

theorem closed (n : ℕ) : IsClosed {g : G | separation e i 1 g ≤ n} := by
  have eq : {g : G | separation e i 1 g ≤ n} =
      ⋂ f, ⋂ _ : Probe e i f, {g | |f 1 - f g| ≤ (n:ℝ)} := by
    ext x
    simp only [mem_ofPred_eq,mem_iInter]
    exact ⟨fun a f k => (h.bound k 1 x).trans a,separation_le (Nat.cast_nonneg _)⟩
  rw [eq]
  exact isClosed_iInter fun _ => isClosed_iInter fun p =>
    isClosed_le (continuous_const.sub p.cont).abs continuous_const

theorem bounded : ∃ C : ℝ, 0 < C ∧ ∀ᶠ g : G in 𝓝 1, separation e i 1 g < C := by
  have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  have : T2Space G := e.exp.symm.isEmbedding.t2Space
  have cover : ⋃ n : ℕ, {g : G | separation e i 1 g ≤ n} = univ := by
    apply eq_univ_of_forall
    intro g
    obtain ⟨n,k⟩ := exists_nat_gt (separation e i 1 g)
    exact mem_iUnion.mpr ⟨n,k.le⟩
  obtain ⟨n,y,b⟩ := nonempty_interior_of_iUnion_of_closed h.closed cover
  have m : separation e i 1 y ≤ n := interior_subset b
  have a : Tendsto (y * ·) (𝓝 (1:G)) (𝓝 y) := by
    simpa using! (continuous_const.mul continuous_id : Continuous (y * ·)).tendsto 1
  refine ⟨n+n+1,by positivity,?_⟩
  filter_upwards [a.eventually (mem_interior_iff_mem_nhds.mp b)] with g hg
  rw [← h.left y,mul_one]
  exact (h.triangle y 1 _).trans_lt
    (lt_add_one _ |>.trans_le' (add_le_add ((h.swap y 1).trans_le m) hg))

theorem small (x : G) {r : ℝ} (p : 0 < r) :
    ∀ᶠ y : G in 𝓝 x, separation e i x y < r := by
  obtain ⟨C,c,k⟩ := h.bounded
  have hr := div_pos c p
  have a : Tendsto (fun y => h.dil (C/r) (x⁻¹*y)) (𝓝 x) (𝓝 1) := by
    simpa only [Function.comp_def,Pi.mul_apply,id_eq,inv_mul_cancel,h.dil_one] using!
      ((h.dil_cont (C/r)).comp (continuous_const.mul continuous_id :
        Continuous (fun y => x⁻¹*y))).tendsto x
  filter_upwards [a.eventually k] with y hy
  rw [← h.dil_one (C/r),h.scale hr,← h.left x,mul_one,mul_inv_cancel_left,
    div_mul_eq_mul_div,div_lt_iff₀ p] at hy
  exact (mul_lt_mul_iff_right₀ c).mp hy

end QINilpotent.PaperII.Audit.Layers
