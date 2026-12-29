module

public import QINilpotent.PaperII.ShortVector.Centre
public import QINilpotent.PaperII.Binary.String

/-! The highest-vector comparison identifies the two root actions with inner derivations of the alternating matrix pair. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul Cut LastLowering RankOne
open WallVolume WallSpectrum

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B : L →L[ℝ] L} {n j k : ℕ} {u v : L} {θ t : ℝ}
    {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {W : Type*} [LieRing W] [LieAlgebra ℝ W] {P : PeriodicModel.Pair ℝ W}
open OrthogonalModel SymbolLoss Images
open scoped Submodule

namespace PairModel
variable (f : Frame P U r) (d : Data (fullGroup H.horizontal) Y α U)
    (h : Summit (fullGroup H.horizontal) Y μ x) (g : μ (coroot α) = r)

noncomputable def image : V →ₗ[ℝ] algebra P := (includeOdd P).comp (f.equiv d h g).toLinearMap

theorem image_eq (v : V) : (image f d h g v).val = (f.equiv d h g v).val := rfl

theorem act_lie {a : W} (m : a ∈ P.k) (b c : algebra P) :
    act m ⁅b,c⁆ = ⁅act m b,c⁆ + ⁅b,act m c⁆ :=
  Subtype.ext (leibniz_lie a b.val c.val)

theorem down (u : U) : Acts (image f d h g) (d.lower u) (act (f.low u)) := by
  refine ⟨act_lie _,fun v => Subtype.ext ?_⟩
  rw [act_apply,image_eq,image_eq,f.lower d h g]

theorem up (u : U) : Acts (image f d h g) ((d.lower u)†) (act (f.high u)) := by
  refine ⟨act_lie _,fun v => Subtype.ext ?_⟩
  rw [act_apply,image_eq,image_eq,f.raise d h g]

theorem lowerings {γ : T →ₗ[ℝ] ℝ} (m : γ ∈ nodes (fullGroup H.horizontal) Y)
    (n : X ∈ rootSpace (fullGroup H.horizontal) T (-γ)) : ∃ u, d.lower u = X := by
  have b := m.1
  rw [d.single,Set.mem_singleton_iff] at b
  rw [b,← d.range] at n
  exact n

theorem target (s : SimpleEven P) : Target H (image f d h g) := by
  refine ⟨Images.action h ?_,fun z m => ?_⟩
  · intro γ a X b
    obtain ⟨u,rfl⟩ := lowerings d a b
    exact ⟨⟨_,down f d h g u⟩,⟨_,up f d h g u⟩⟩
  have n (u) : d.lower u ∈ derived (alg (fullGroup H.horizontal)) :=
    root_derived d.torus.le (d.member u) (neg_ne_zero.mpr d.ne)
  have l (u) : ⁅f.F u,z.val⁆ = 0 :=
    congrArg Subtype.val (m _ (n u) _ (down f d h g u))
  have b (u) : ⁅f.R u,z.val⁆ = 0 :=
    congrArg Subtype.val (m _ ((stable_alg d.closed d.polar).derived_stable (n u))
      _ (up f d h g u))
  obtain ⟨u,a⟩ := d.parameter
  apply Subtype.ext
  apply zero f s (by rw [← g]; exact (d.mark_positive h).ne') a z.property
  have k := f.total (LinearMap.ker (LieAlgebra.ad ℝ W z.val))
    (fun u => show ⁅z.val,f.F u⁆ = 0 by rw [← lie_skew,l,neg_zero])
    (fun u => show ⁅z.val,f.R u⁆ = 0 by rw [← lie_skew,b,neg_zero])
    (fun u v => show ⁅z.val,⁅f.R u,f.F v⁆⁆ = 0 by
      rw [← lie_skew,lie_lie,l,b,lie_zero,lie_zero,sub_zero,neg_zero])
  intro X e
  rw [← lie_skew,show ⁅z.val,X⁆ = 0 from k e,neg_zero]

end PairModel

end QINilpotent.PaperII.Short
