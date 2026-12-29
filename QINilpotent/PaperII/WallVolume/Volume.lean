module

public import QINilpotent.PaperII.WallVolume.Selection

/-! A positive volume with integral Carnot degree and loss. -/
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

structure Volume (H : Stratified e D i c) (μ α : T →ₗ[ℝ] ℝ) (θ : ℝ) where
  size : ℕ
  basis : Basis (Fin size) ℝ (positivePart H μ α θ)
  layer : Fin size → ℕ
  defect : Fin size → ℕ
  sorted : Monotone layer
  word : ∀ a, WallWord e i μ α (layer a) (defect a) (basis a)
  pos : ∀ a, 0 < amount θ (layer a) (defect a)

theorem volume_exists (d : Setting H Y μ α θ) : Nonempty (Volume H μ α θ) := by
  obtain ⟨b,hb⟩ := basis_in (positive_span d).symm
  choose v k h hk using hb
  let f := _root_.Tuple.sort v
  refine ⟨⟨_,b.reindex f.symm,v ∘ f,k ∘ f,_root_.Tuple.monotone_sort v,?_,fun a => hk (f a)⟩⟩
  intro a
  rw [Basis.reindex_apply]
  exact h (f a)

namespace Volume
variable (b : Volume H μ α θ)

noncomputable def vectors := (positivePart H μ α θ).subtype ∘ b.basis

noncomputable def weights := fun a => amount θ (b.layer a) (b.defect a)

noncomputable def degree := ∑ a, (b.layer a + 1)

noncomputable def loss := ∑ a, b.defect a

theorem rank : finrank ℝ (positivePart H μ α θ) = b.size :=
  (finrank_eq_card_basis b.basis).trans (Fintype.card_fin _)

theorem weight_sum : ∑ a, b.weights a = (b.degree:ℝ)*θ - (b.loss:ℝ) := by
  simp only [weights,amount,degree,loss,Nat.cast_sum,Finset.sum_mul,Finset.sum_sub_distrib]

theorem resolution (d : Setting H Y μ α θ) : Frame H μ α θ b.vectors b.weights := by
  obtain ⟨a,ma⟩ := d.realises
  exact resolve_of_order ma d.diagonal (wall_stable H μ α) (b := b.basis) b.sorted
    (fun a => (b.word a).degree) ⟨b.pos,fun a => d.word (b.word a)⟩

theorem nonempty (d : Setting H Y μ α θ) : 0 < b.size := by
  have p := d.maximum_pos (b.resolution d)
  by_contra! h
  have : IsEmpty (Fin b.size) := ⟨fun i => Nat.not_lt_zero _ (lt_of_lt_of_le i.isLt h)⟩
  rw [Finset.sum_of_isEmpty] at p
  exact (lt_irrefl _ p)

end Volume

end QINilpotent.PaperII.WallVolume
