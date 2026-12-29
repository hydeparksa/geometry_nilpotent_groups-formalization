module

public import QINilpotent.PaperII.WallVolume.Loss

/-! Carnot weight and non-vanishing of the product with the positive volume. -/
@[expose] public section
namespace QINilpotent.PaperII.WallVolume
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open WallSpectrum DoubleWall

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
    {C : Chain L n}

omit [FiniteDimensional ℝ V] in
theorem insert_weight (H : Stratified e D i c) (hu : u ∈ stratum e i k)
    (hc : chainWeight e D j C) :
    chainWeight e D (k+1+j) (insertAt n u C) := by
  intro r hr
  have eq : pushChain (D.linear e r) n C = r^j • C :=
    ContinuousLinearMap.ext (hc r hr)
  have he : pushChain (D.linear e r) _ (insertAt n u C) = r^(k+1+j) • insertAt n u C := by
    rw [push_insert,H.weight hu hr,eq,insert_scale,map_smul,smul_smul,← pow_add]
  exact DFunLike.congr_fun he

omit [FiniteDimensional ℝ V] in
theorem pile_weight (H : Stratified e D i c) {l : Fin s → ℕ} (hp : ∀ a, p a ∈ stratum e i (l a))
    (hc : chainWeight e D j C) :
    chainWeight e D ((∑ a, (l a + 1)) + j) (pile n p C) := by
  induction s with
  | zero => rw [Finset.sum_of_isEmpty,zero_add]; exact hc
  | succ s ih =>
    rw [Fin.sum_univ_succ,add_assoc,pile_step]
    exact insert_weight H (hp 0) (ih (l := Fin.tail l) (p := Fin.tail p) fun a => hp a.succ)

namespace Volume
variable (b : Volume H μ α θ)

theorem weight (hc : chainWeight e D j C) :
    chainWeight e D (b.degree+j) (pile n b.vectors C) :=
  pile_weight H (l := b.layer) (fun a => (b.word a).degree) hc

theorem cycle (d : Setting H Y μ α θ) (hc : C ∈ cyclesOn H (zeroPart H μ α θ) n) :
    pile n b.vectors C ∈ cyclesOn H (wall e i μ α) (n+b.size) := by
  exact (((b.resolution d).cycles H n).ge (Submodule.mem_map_of_mem hc)).1

theorem live (d : Setting H Y μ α θ) (hc : C ∈ cyclesOn H (zeroPart H μ α θ) n)
    (nz : C ∉ boundsOn H (zeroPart H μ α θ) n) :
    pile n b.vectors C ∉ boundsOn H (wall e i μ α) (n+b.size) :=
  mt ((b.resolution d).reflects H hc.1).mp nz

theorem maximal (d : Setting H Y μ α θ) (hc : C ∈ cyclesOn H (zeroPart H μ α θ) n) :
    pushChain (step H μ α θ) _ (pile n b.vectors C) =
      Real.exp (∑ a, b.weights a) • pile n b.vectors C :=
  eigen.mp (((b.resolution d).cycles H n).ge (Submodule.mem_map_of_mem hc)).2

end Volume

end QINilpotent.PaperII.WallVolume
