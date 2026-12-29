module

public import QINilpotent.PaperII.ShortFixed.Shift

/-! Multiplication by the given line is exact. This splits the ordinary chain dimension into the complementary dimension and its translate. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul Cut LastLowering RankOne
open RankOne.Data (label)

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {a : V ≃ₗ[ℝ] V} {A B : L →L[ℝ] L} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {p : Fin s → L} {w : Fin s → ℝ} {N : Submodule ℝ L}
    {U W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L} {ρ : Rep (fullGroup H.horizontal) W}
    {z : W}
    {C : Chain L n}
    {m l : ℕ} {ξ : L →L[ℝ] ℝ}
    {f : Alt U (Chain L n) k} {g : Alt U (Chain L (n+1)) k}

namespace Parameters
variable (d : Parameters (fullGroup H.horizontal) Y α U)

noncomputable def inserted (u : L) (j : ℕ) (t : ℝ) (n k : ℕ) :
    Submodule ℝ (Alt U (Chain L (n+1)) k) :=
  (d.cells j t n k).map (LinearMap.compAlternatingMapₗ ℝ (insertAt n u))

theorem image_insert (a : Pairing H Y α l θ u ξ) :
    d.cells (l+j) (θ+t) (n+1) k ⊓ LinearMap.ker
      (LinearMap.compAlternatingMapₗ ℝ (insertAt (n+1) u)) = d.inserted u j t n k := by
  apply le_antisymm
  · rintro g ⟨hg,m⟩
    refine ⟨_,d.remove a hg,AlternatingMap.ext fun r => ?_⟩
    have e : insertAt (n+1) u (g r) = 0 := DFunLike.congr_fun (LinearMap.mem_ker.mp m) r
    have b := homotopy ξ u (g r)
    rw [e,map_zero,zero_add,a.dual,one_smul] at b
    exact b
  rintro _ ⟨f,hf,rfl⟩
  exact ⟨d.insert a.toLine hf,LinearMap.mem_ker.mpr
    (AlternatingMap.ext fun r => insert_twice u (f r))⟩

theorem image_zero (a : Pairing H Y α l θ u ξ) :
    d.cells j t 0 k ⊓ LinearMap.ker (LinearMap.compAlternatingMapₗ ℝ (insertAt 0 u)) = ⊥ := by
  apply bot_unique
  rintro f ⟨_,m⟩
  apply (Submodule.mem_bot ℝ).mpr
  apply AlternatingMap.ext
  intro r
  have e : insertAt 0 u (f r) = 0 := DFunLike.congr_fun (LinearMap.mem_ker.mp m) r
  have b := constant ξ u (f r)
  rw [e,map_zero,a.dual,one_smul] at b
  exact b.symm

variable [FiniteDimensional ℝ U]

theorem rank_zero (a : Pairing H Y α l θ u ξ) :
    finrank ℝ (d.cells j t 0 k) = finrank ℝ (d.inserted u j t 0 k) := by
  have h := Euler.rank_restriction (d.cells j t 0 k)
    (LinearMap.compAlternatingMapₗ ℝ (insertAt 0 u))
  rw [d.image_zero a,finrank_bot,add_zero] at h
  exact h.symm

theorem rank (a : Pairing H Y α l θ u ξ) :
    finrank ℝ (d.cells (l+j) (θ+t) (n+1) k) =
    finrank ℝ (d.inserted u (l+j) (θ+t) (n+1) k) + finrank ℝ (d.inserted u j t n k) := by
  have h := Euler.rank_restriction (d.cells (l+j) (θ+t) (n+1) k)
    (LinearMap.compAlternatingMapₗ ℝ (insertAt (n+1) u))
  rw [d.image_insert a] at h
  exact h.symm


end Parameters

end QINilpotent.PaperII.Short
