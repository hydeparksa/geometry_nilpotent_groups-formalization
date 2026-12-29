module

public import QINilpotent.PaperII.Cut.Band

/-! Adding a neutral subalgebra to either open spectral half
again gives a subalgebra. -/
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

omit [FiniteDimensional ℝ V]

theorem ad_eig (m : Realises H a A) (hx : x ∈ eig A r) (hy : y ∈ eig A s) :
    e.ad x y ∈ eig A (r+s) := by
  rw [mem_eig,Homology.bracket m,mem_eig.mp hx,mem_eig.mp hy,map_smul e.ad,smul_apply,map_smul,
    smul_smul,Real.exp_add]

theorem ad_band (m : Realises H a A) (closed : ∀ r ∈ S, ∀ s ∈ S, r+s ∈ S)
    (hx : x ∈ band A S) (hy : y ∈ band A S) : e.ad x y ∈ band A S := by
  refine band_induction (motive := fun z => e.ad z y ∈ band A S) hx ?_ (by simp) ?_
  · intro r hr x hx
    refine band_induction (motive := fun z => e.ad x z ∈ band A S) hy ?_ (by simp) ?_
    · exact fun s hs _ h => in_band (closed r hr s hs) (ad_eig m hx h)
    · intro u v hu hv; rw [map_add]; exact Submodule.add_mem _ hu hv
  · intro u v hu hv; rw [map_add e.ad,add_apply]; exact Submodule.add_mem _ hu hv

theorem ad_zero (m : Realises H a A) (hx : x ∈ band A S) (hy : y ∈ eig A 0) :
    e.ad x y ∈ band A S := by
  refine band_induction (motive := fun z => e.ad z y ∈ band A S) hx ?_ (by simp) ?_
  · intro r hr x hx
    exact in_band (S := S) (by rw [add_zero]; exact hr) (ad_eig m hx hy)
  · intro u v hu hv; rw [map_add e.ad,add_apply]; exact Submodule.add_mem _ hu hv

theorem stable_sup (m : Realises H a A) (closed : ∀ r ∈ S, ∀ s ∈ S, r+s ∈ S)
    (p : P ≤ eig A 0) (h : FlagVolume.Stable e P) :
    FlagVolume.Stable e (band A S ⊔ P) := by
  intro x hx' y hy'
  obtain ⟨x,hx,u,hu,rfl⟩ := Submodule.mem_sup.mp hx'
  obtain ⟨y,hy,v,hv,rfl⟩ := Submodule.mem_sup.mp hy'
  rw [map_add e.ad,add_apply,map_add,map_add,ExpChart.ad_skew H.smooth u y]
  refine Submodule.add_mem _ (Submodule.mem_sup_left ?_) (Submodule.add_mem_sup ?_ (h _ hu _ hv))
  · exact Submodule.add_mem _ (ad_band m closed hx hy) (ad_zero m hx (p hv))
  · exact Submodule.neg_mem _ (ad_zero m hy (p hu))

end QINilpotent.PaperII.Cut
