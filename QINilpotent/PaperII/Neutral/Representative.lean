module

public import QINilpotent.PaperII.Neutral.Remove

/-! A maximal eigenclass has a representative in the maximal subcomplex. -/
@[expose] public section
namespace QINilpotent.PaperII.Neutral
open Module Forms Homology Cut Set
open scoped ContDiff

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] {m n s : ℕ} {x y : L} {M N P : Submodule ℝ L}
    {C : Chain L n} {u : Fin n → L} {p : Fin s → L}
    {G V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    {A : L →L[ℝ] L} {r t : ℝ} {w : Fin s → ℝ} {W : Submodule ℝ L}

omit [FiniteDimensional ℝ L] in
theorem Diagonal.preserves (d : Diagonal e i A M) (lie : ∀ x y, A (e.ad x y) = e.ad (A x) (A y)) :
    Preserves e M A := by
  refine ⟨lie,?_⟩
  suffices M ≤ M.comap A.toLinearMap from fun _ hx => this hx
  refine d.trans (Submodule.span_le.mpr ?_)
  rintro x ⟨hx,_,r,_,hr⟩
  change A x ∈ M
  rw [mem_eig.mp hr]
  exact M.smul_mem _ hx

omit [FiniteDimensional ℝ L] in
theorem remove_head (f : Chain L n →ₗ[ℝ] Chain L n) (B C : Chain L n) (l : ℝ)
    (h : f B = l • B) : f (B+C) + (-l) • (B+C) = f C + (-l) • C := by
  rw [map_add,h,smul_add,add_add_add_comm]
  have z : l • B + (-l) • B = 0 := by rw [← add_smul,add_neg_cancel,zero_smul]
  rw [z,zero_add]

theorem Resolution.representative (h : Resolution e A M N p w) (H : Stratified e D i c)
    (m : Preserves e M A) (hs : FlagVolume.Stable e M)
    {C : Chain L (n+s)} (hc : C ∈ cyclesOn H M (n+s))
    (he : pushChain A _ C + (-Real.exp (∑ j, w j)) • C ∈ boundsOn H M (n+s)) :
    ∃ B ∈ maxCycles H M A (∑ j, w j) (n+s), ∃ D ∈ boundsOn H M (n+s), C = B + D := by
  obtain ⟨W,_,hw,rfl⟩ := h.full
  obtain ⟨B,hB,D,hD,rfl⟩ := Submodule.mem_sup.mp (h.positive.decompose hw h.neutral n hc.1)
  obtain ⟨E,hE,rfl⟩ := Submodule.mem_map.mp hB
  have hm := h.positive.maximal h.neutral hE
  rw [remove_head _ _ _ _ (eigen.mp hm)] at he
  have hb := remove_low m H hD he
  have hz := ((cyclesOn H (frame p ⊔ W) (n+s)).add_mem_iff_left (x := pile n p E) (y := D) (bounds_le H hs _ hb)).mp hc
  exact ⟨_,⟨hz,hm⟩,_,hb,rfl⟩

end QINilpotent.PaperII.Neutral
