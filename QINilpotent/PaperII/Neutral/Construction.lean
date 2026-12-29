module

public import QINilpotent.PaperII.Neutral.Order

/-! The maximal-weight computation for a graded subalgebra with a homogeneous eigenbasis. -/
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

noncomputable abbrev positiveSpace (A : L →L[ℝ] L) (M : Submodule ℝ L) :=
  M ⊓ band A (Ioi 0)

noncomputable abbrev neutralSpace (A : L →L[ℝ] L) (M : Submodule ℝ L) :=
  M ⊓ eig A 0

variable {a : V ≃ₗ[ℝ] V}

theorem resolve_of_order (m : Variation.Realises H a A) (d : Diagonal e i A M)
    (hs : FlagVolume.Stable e M) {b : Basis (Fin s) ℝ (positiveSpace A M)}
    {v : Fin s → ℕ} (mo : Monotone v) (g : ∀ j, (b j : L) ∈ stratum e i (v j))
    (pos : Positive A ((positiveSpace A M).subtype ∘ b) w) :
    Resolution e A M (neutralSpace A M) ((positiveSpace A M).subtype ∘ b) w := by
  refine ⟨Homology.bracket m,pos,triangular_of_order H g mo ?_ ?_,
    independent_basis b,?_,?_,inf_le_right,?_⟩
  · rw [frame_basis]
    intro x hx y hy
    exact ⟨hs x hx.1 y hy.1, ad_band m (fun _ hr _ ht => add_pos hr ht) hx.2 hy.2⟩
  · rw [frame_basis]
    intro x hx y hy
    exact ⟨hs x hx.1 y hy.1,ad_zero m hx.2 hy.2⟩
  · rw [frame_basis]
    exact (band_disjoint A (Ioi_disjoint_Iic le_rfl)).mono inf_le_right
      (inf_le_right.trans (in_band le_rfl))
  · intro x hx y hy
    have b := ad_eig m hx.2 hy.2
    rw [add_zero] at b
    exact ⟨hs x hx.1 y hy.1,b⟩
  · rw [frame_basis]
    exact d.full

theorem resolve (m : Variation.Realises H a A) (d : Diagonal e i A M)
    (hs : FlagVolume.Stable e M) :
    let P := positiveSpace A M
    ∃ (b : Basis (Fin (finrank ℝ P)) ℝ P) (w : Fin (finrank ℝ P) → ℝ),
      Resolution e A M (neutralSpace A M) (P.subtype ∘ b) w := by
  intro P
  obtain ⟨b,v,w,mo,g,pos⟩ := ordered_basis (d.select (Ioi 0))
  exact ⟨b,w,resolve_of_order m d hs (b := b) mo g pos⟩

omit [FiniteDimensional ℝ L] in
theorem Resolution.sum_spec (h : Resolution e A M N p w) (hM : x ∈ M)
    (hx : x ∈ eig A r) (hr : 0 < r) (ne : x ≠ 0) : 0 < ∑ j, w j := by
  apply h.positive.sum_pos
  by_contra! hz
  obtain ⟨W,nw,hw,eq⟩ := h.full
  have sx : s = 0 := by omega
  subst s
  rw [frame_nil,bot_sup_eq] at eq
  subst W
  have incl : M ≤ band A (Iic 0) := by
    refine hw.trans (Submodule.span_le.mpr ?_)
    rintro y (hy|⟨t,ht,hy⟩)
    · exact in_band le_rfl (h.neutral hy)
    · exact in_band ht.le hy
  exact ne (Submodule.disjoint_def.mp (band_disjoint A (Ioi_disjoint_Iic le_rfl))
    x (in_band hr hx) (incl hM))

end QINilpotent.PaperII.Neutral
