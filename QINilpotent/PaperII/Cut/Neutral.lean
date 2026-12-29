module

public import QINilpotent.PaperII.Cut.Layer

/-! In the fixed space put every higher layer on the selected
side. Closure under brackets then reduces to one condition on
the horizontal and second layers. -/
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

noncomputable def selected (H : Stratified e D i c) (A : L →L[ℝ] L)
    (E : Submodule ℝ V) (M : Submodule ℝ L) : Submodule ℝ L :=
  eig A 0 ⊓ E.comap H.first ⊓ M.comap (H.layer 1)

noncomputable def left (H : Stratified e D i c) (A : L →L[ℝ] L)
    (E : Submodule ℝ V) (M : Submodule ℝ L) :=
  band A (Ioi 0) ⊔ selected H A E M

noncomputable def right (A : L →L[ℝ] L) (U : Submodule ℝ L) :=
  band A (Iio 0) ⊔ U

theorem graded_selected (m : Realises H a A) (E : Submodule ℝ V) (M : Submodule ℝ L) :
    FlagVolume.Graded H (selected H A E M) := by
  rintro j x ⟨⟨hx,h⟩,k⟩
  refine ⟨⟨graded_eig m 0 j x hx,?_⟩,?_⟩
  · change H.first (H.layer j x) ∈ E
    by_cases t : j = 0
    · rw [t,← H.incl_first,H.first_incl]
      exact h
    rw [first_higher H t (H.layer_mem _ _)]
    exact E.zero_mem
  · change H.layer 1 (H.layer j x) ∈ M
    by_cases t : j = 1
    · rw [t,H.layer_eq (H.layer_mem _ _)]
      exact k
    rw [H.layer_zero t (H.layer_mem _ _)]
    exact M.zero_mem

omit [FiniteDimensional ℝ V] in
theorem stable_selected (m : Realises H a A)
    (ad : ∀ v ∈ E, ∀ w ∈ E, e.ad (i v) (i w) ∈ M) :
    FlagVolume.Stable e (selected H A E M) := by
  rintro x ⟨⟨hx,h⟩,_⟩ y ⟨⟨hy,k⟩,_⟩
  refine ⟨⟨by simpa using ad_eig m hx hy,?_⟩,?_⟩
  · change H.first (e.ad x y) ∈ E
    rw [H.first_ad]; exact E.zero_mem
  · change H.layer 1 (e.ad x y) ∈ M
    rw [H.layer_ad_one,← H.incl_first,← H.incl_first]
    exact ad _ h _ k

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]

theorem left_first (ht : A (i v) = i v) (hv : v ∈ E) : i v ∈ left H A E M := by
  apply Submodule.mem_sup_right
  refine ⟨⟨fixed.mpr ht,show H.first (i v) ∈ E by rw [H.first_incl]; exact hv⟩,?_⟩
  change H.layer 1 (i v) ∈ M
  rw [H.layer_zero (by decide : 0 ≠ 1) (mem_first_stratum _ _ _)]
  exact M.zero_mem

theorem left_second (t : x ∈ eig A 0) (m : x ∈ M) (h : x ∈ stratum e i 1) :
    x ∈ left H A E M :=
  Submodule.mem_sup_right ⟨⟨t,show H.first x ∈ E by
    rw [first_higher H (by decide) h]; exact E.zero_mem⟩,
    show H.layer 1 x ∈ M by rw [H.layer_eq h]; exact m⟩

end QINilpotent.PaperII.Cut
