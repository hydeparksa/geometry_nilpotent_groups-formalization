module

public import QINilpotent.PaperII.Cut.Neutral

/-! To prove that the two sides span it suffices to check the
generators and their pairwise brackets. All higher layers are covered
by the spectral decomposition. -/
@[expose] public section
namespace QINilpotent.PaperII.Cut
open Module Filter Topology Set Metric Variation Adapted Homology Retract
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {n j : ℕ}
    {x y : L} {r s : ℝ} {S R : Set ℝ} {P Q U M : Submodule ℝ L}
    {E : Submodule ℝ V} {v w : V}

noncomputable def combined (H : Stratified e D i c) (A : L →L[ℝ] L)
    (E : Submodule ℝ V) (M U : Submodule ℝ L) := left H A E M ⊔ right A U

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ L] in
theorem nonzero (t : x ∈ eig A r) (ne : r ≠ 0) : x ∈ combined H A E M U := by
  rcases ne.lt_or_gt with h|h
  · exact Submodule.mem_sup_right (Submodule.mem_sup_left (in_band (S := Iio 0) h t))
  · exact Submodule.mem_sup_left (Submodule.mem_sup_left (in_band (S := Ioi 0) h t))

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ L] in
theorem combined_le (H : Stratified e D i c) (E : Submodule ℝ V) (M : Submodule ℝ L)
    (q : U ≤ eig A 0) : combined H A E M U ≤ band A univ := by
  have b (S : Set ℝ) : band A S ≤ band A univ := band_le fun _ _ => in_band (mem_univ _)
  exact sup_le (sup_le (b _) ((inf_le_left.trans inf_le_left).trans (in_band (mem_univ _))))
    (sup_le (b _) (q.trans (in_band (mem_univ _))))

theorem higher (m : Realises H a A) (q : U ≤ eig A 0)
    (h : ∀ v, i v ∈ combined H A E M U)
    (lt : 2 ≤ n) (hx : x ∈ stratum e i n) : x ∈ combined H A E M U := by
  have g (v) : i v ∈ band A univ := combined_le H E M q (h v)
  have he := stratum_le g (fun v _ k => ad_band m (fun _ _ _ _ => mem_univ _) (g v) k) n hx
  rw [← H.layer_eq hx]
  refine band_induction (motive := fun x => H.layer n x ∈ combined H A E M U) he ?_ (by simp) ?_
  · intro r _ y hy
    have t := graded_eig m r n y hy
    by_cases ne : r = 0
    · subst r
      refine Submodule.mem_sup_left (Submodule.mem_sup_right ⟨⟨t,?_⟩,?_⟩)
      · change H.first (H.layer n y) ∈ E
        rw [first_higher H (by omega : n ≠ 0) (H.layer_mem n y)]
        exact E.zero_mem
      · change H.layer 1 (H.layer n y) ∈ M
        rw [H.layer_zero (by omega : n ≠ 1) (H.layer_mem _ _)]
        exact M.zero_mem
    exact nonzero t ne
  · intro y z hy hz; rw [map_add]; exact Submodule.add_mem _ hy hz

theorem span (m : Realises H a A) (q : U ≤ eig A 0)
    (h : ∀ v, i v ∈ combined H A E M U)
    (k : ∀ v w, e.ad (i v) (i w) ∈ combined H A E M U) :
    combined H A E M U = ⊤ := by
  apply top_unique
  rw [← H.total]
  apply iSup_le
  intro n
  match n with
  | 0 => rw [stratum]; rintro _ ⟨v,rfl⟩; exact h _
  | 1 =>
    rw [stratum]
    apply Submodule.span_le.mpr
    rintro _ ⟨v,y,hy,rfl⟩
    rw [stratum] at hy
    obtain ⟨w,rfl⟩ := hy
    exact k _ _
  | n+2 => exact fun _ hx => higher m q h (by omega) hx

end QINilpotent.PaperII.Cut
