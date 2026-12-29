module

public import QINilpotent.PaperII.RankFixed.Euler

/-! A homogeneous cycle fixed by the normalised chamber group and by every raising flow gives a highest ray. -/
@[expose] public section
namespace QINilpotent.PaperII.RankOne
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul Cut LastLowering WallVolume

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
    {C : Chain L n} {l m : ℕ} {a₁ a₂ a₃ : U}
    {I : Type*} [Fintype I] {b : OrthonormalBasis I ℝ U}

namespace Data
variable (d : Data (fullGroup H.horizontal) Y α U)
    (h : Summit (fullGroup H.horizontal) Y μ x)

include d h in
theorem based_cycle (even : Even j) (w : C ∈ grade e D j n)
    (b : ∀ X, Based (fullGroup H.horizontal) Y μ α X → pushChain (extend H X) n C = C)
    (a : X ∈ operators (Mstar (fullGroup H.horizontal) Y)) :
    pushChain (extend H X) n C = C := by
  rcases d.normalise h a with e|e
  · exact b X e
  rw [← d.even_action w a even,b (-X) e]

include h in
theorem cycle_test {C : Chain L (n+1)} (even : Even j) (w : C ∈ grade e D j (n+1))
    (p : 0 < t) (v : C ∈ level (axis H α) (n+1) t)
    (z : Cycle e C) (m : C ∉ LinearMap.range (boundaryMap H (n+1)))
    (f : ∀ X, Based (fullGroup H.horizontal) Y μ α X → pushChain (extend H X) _ C = C)
    (a : ∀ u s, pushChain (extend H (flow ((d.lower u)†) s)) _ C = C) :
    positiveTest H (fullGroup H.horizontal) := by
  obtain ⟨W,ng,ip,fd,σ,q,word⟩ := words_exist e i c
  obtain ⟨b⟩ := bridge d.polar word n j
  have hc : C ∈ cycles e D n j := ⟨z,graded_iff.mp w⟩
  apply d.peak_test (tested d.polar word n j) (ν := label μ α j t) (z := b.proj C)
  · refine ⟨fun l => m ((b.exact C hc).mp l),?_,?_,?_⟩
    · have r := d.class_weight (j := j) (n := n) (k := 0) (t := t) (z := b.proj C)
        h.toGenerated word
      rw [zero_smul,add_zero,Nat.cast_zero,mul_zero,add_zero] at r
      apply r.mpr
      rw [← b.natural _ d.axis_mem _ hc,← show axis H α = extend H (flow (coroot α).val 1) from rfl,eigen.mp v,map_smul]
    · intro X l
      rw [← b.natural _ (d.chamber l).full _ hc,d.based_cycle h even w f l]
    intro u
    rw [d.R_apply]
    apply Detection.kills_of_constant
    intro s
    rw [← b.natural _ (d.closed.line (d.upper u).1 s) _ hc,a]
  have r := d.label_value μ j 0 t
  rw [zero_smul,add_zero,Nat.cast_zero,mul_zero,add_zero] at r
  rwa [r]

end Data

end QINilpotent.PaperII.RankOne
