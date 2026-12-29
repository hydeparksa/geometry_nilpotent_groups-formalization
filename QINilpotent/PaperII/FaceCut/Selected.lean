module

public import QINilpotent.PaperII.FaceCut.Eigen

/-! All positive vectors are spanned by the selected multidegrees, including when the cut lies on a wall. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne LastLowering
open scoped Submodule
open Cut

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A : V →L[ℝ] V} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {J I : Set (T →ₗ[ℝ] ℝ)}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L} {C : Chain L n} {N : Submodule ℝ L}
    {ι : Type*} [DecidableEq ι] [Fintype ι] {d : Listing (fullGroup H.horizontal) Y μ ι}
    {a₀ : Option ι → ℤ} {m : Model H W}
    {r₁ r₂ : List ι} {a b : Option ι → ℤ} {o l : ι} {z w : W} {P : Submodule ℝ W}
    {p : Ramp ι} {F₀ : Finset (Option ι → ℤ)}
namespace Spectrum
variable (s₀ : Spectrum d m)
include s₀

theorem span_leaf (h : ∀ a, s₀.present a → s₀.space a ≤ N) : leafSpace e i d.face ≤ N := by
  refine iSup_le (fun n => (s₀.layers n N).mpr ?_)
  intro a k v
  exact h a ⟨by omega,s₀.active_iff.mpr v⟩

theorem diagonal_cut (p : Ramp ι) : Diagonal e i (d.cut p) (leafSpace e i d.face) := by
  refine s₀.span_leaf ?_
  intro a k u h
  obtain ⟨n,v⟩ : ∃ n : ℕ, a none = (n:ℤ)+1 :=
    ⟨(a none-1).toNat,by have := k.1; omega⟩
  exact Submodule.subset_span ⟨s₀.in_leaf k.1 h,
    ⟨n,stratum_restrict e i d.face n (s₀.mem v h)⟩,_,mem_univ _,s₀.cut_scalar p k.1 h⟩

theorem in_plus (k : 0 < a none) (g : 0 < p.score a) : s₀.space a ≤ d.plus p := by
  intro u h
  exact ⟨s₀.in_leaf k h,in_band (show (0:ℝ) < p.score a by exact_mod_cast g)
    (s₀.cut_scalar p k h)⟩

theorem span_plus (h : ∀ a, s₀.present a → 0 < p.score a → s₀.space a ≤ N) :
    d.plus p ≤ N := by
  have split : leafSpace e i d.face ≤ (d.plus p ⊓ N) ⊔ band (d.cut p) (Iic 0) := by
    refine s₀.span_leaf ?_
    intro a k
    rcases lt_or_ge 0 (p.score a) with g|g
    · exact le_sup_of_le_left (le_inf (s₀.in_plus k.1 g) (h a k g))
    refine le_sup_of_le_right ?_
    intro u t
    exact in_band (show (p.score a:ℝ) ≤ 0 by exact_mod_cast g) (s₀.cut_scalar p k.1 t)
  rintro u ⟨hu,hw⟩
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp (split hu)
  have f := (Submodule.add_mem_iff_right _ hx.1.2).mp hw
  rw [Submodule.disjoint_def.mp (band_disjoint (d.cut p) (Ioi_disjoint_Iic le_rfl)) y f hy,
    add_zero]
  exact hx.2

end Spectrum

end QINilpotent.PaperII.Higher
