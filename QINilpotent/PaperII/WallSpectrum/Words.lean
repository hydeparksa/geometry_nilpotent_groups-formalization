module

public import QINilpotent.PaperII.WallSpectrum.Operator

/-! Wall words with their two integral gradings. The stratum index n has Carnot degree n + 1. -/
@[expose] public section
namespace QINilpotent.PaperII.WallSpectrum
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F W : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {a : V ≃ₗ[ℝ] V} {A B : L →L[ℝ] L} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {p : Fin s → L} {w : Fin s → ℝ} {N : Submodule ℝ L}

inductive WallWord (e : ExpChart G L) (i : V →ₗ[ℝ] L) (μ α : T →ₗ[ℝ] ℝ) :
    ℕ → ℕ → L → Prop
  | first {k : ℕ} {x : V} (hx : x ∈ hSpace T (μ - (k:ℝ) • α)) :
      WallWord e i μ α 0 k (i x)
  | more {l n k : ℕ} {x : V} {u : L} (hx : x ∈ hSpace T (μ - (l:ℝ) • α))
      (h : WallWord e i μ α n k u) : WallWord e i μ α (n+1) (l+k) (e.ad (i x) u)

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]

theorem letter_mem (k : ℕ) {x : V} (h : x ∈ hSpace T (μ - (k:ℝ) • α)) :
    x ∈ piece μ {α} :=
  in_piece (ν := μ - (k:ℝ) • α) (by
    rw [sub_sub_cancel]
    exact AddSubmonoid.mem_closure_singleton.mpr ⟨k,(Nat.cast_smul_eq_nsmul ℝ _ _).symm⟩) h

theorem WallWord.degree (h : WallWord e i μ α n k u) : u ∈ stratum e i n := by
  induction h with
  | first _ => exact mem_first_stratum _ _ _
  | more _ _ ih => exact mem_next_stratum _ ih

theorem WallWord.inside (h : WallWord e i μ α n k u) : u ∈ wall e i μ α := by
  apply mem_algebraSpan (j := n)
  induction h with
  | @first k x hx => exact mem_first_stratum e (i.comp (piece μ {α}).subtype) ⟨x,letter_mem k hx⟩
  | @more l n k x u hx _ ih => exact mem_next_stratum ⟨x,letter_mem l hx⟩ ih

theorem letter_induction {motive : V → Prop} (hx : x ∈ piece μ {α})
    (mem : ∀ (k : ℕ) y, y ∈ hSpace T (μ - (k:ℝ) • α) → motive y)
    (zero : motive 0) (add : ∀ y z, motive y → motive z → motive (y+z)) : motive x := by
  refine face_induction (motive := motive) hx ?_ zero add
  intro ν h y hy
  obtain ⟨k,hk⟩ := AddSubmonoid.mem_closure_singleton.mp h.2
  rw [← Nat.cast_smul_eq_nsmul ℝ] at hk
  apply mem k y
  rwa [hk,sub_sub_cancel]

theorem word_span :
    wall e i μ α = Submodule.span ℝ {u | ∃ n k, WallWord e i μ α n k u} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · refine iSup_le (stratum_le ?_ ?_)
    · intro x
      refine letter_induction (motive := fun v =>
        i v ∈ Submodule.span ℝ {u | ∃ n k, WallWord e i μ α n k u}) x.property
        (fun k _ h => Submodule.subset_span ⟨0,k,.first h⟩) (by simp) ?_
      intro y z hy hz
      rw [map_add]
      exact Submodule.add_mem _ hy hz
    · intro x u hu
      refine letter_induction (motive := fun v =>
        e.ad (i v) u ∈ Submodule.span ℝ {u | ∃ n k, WallWord e i μ α n k u}) x.property
        ?_ (by simp) ?_
      · intro l v hv
        refine Submodule.span_induction (p := fun y _ =>
          e.ad (i v) y ∈ Submodule.span ℝ {u | ∃ n k, WallWord e i μ α n k u}) ?_ (by simp) ?_ ?_ hu
        · rintro y ⟨n,k,h⟩
          exact Submodule.subset_span ⟨_,_,.more hv h⟩
        · intro y z _ _ hy hz
          rw [map_add]
          exact Submodule.add_mem _ hy hz
        · intro r y _ hy
          rw [map_smul]
          exact Submodule.smul_mem _ r hy
      · intro y z hy hz
        rw [map_add,map_add,add_apply]
        exact Submodule.add_mem _ hy hz
  · rintro u ⟨n,k,h⟩
    exact h.inside

end QINilpotent.PaperII.WallSpectrum
