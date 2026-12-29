module

public import QINilpotent.PaperII.WallVolume.Volume

/-! On a cut above one the first lowering forces the volume to have positive loss. -/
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

theorem first_lowering (d : Setting H Y μ α θ) :
    ∃ u ∈ wall e i μ α, u ∈ Cut.eig (step H μ α θ) (θ - 1) ∧ u ≠ 0 := by
  obtain ⟨x,hx,nx⟩ := mem_weights.mp d.highest.occurs
  obtain ⟨X,hX,nX⟩ := mem_adjointWeights.mp d.active.1.2
  have m : X x ∈ hSpace T (μ - ((1:ℕ):ℝ) • α) := by
    simpa only [Nat.cast_one,one_smul,sub_eq_add_neg] using root_shift hX hx
  exact ⟨i (X x),(WallWord.first m).inside,by simpa only [Nat.cast_one] using d.letter m,
    (map_ne_zero_iff i H.injective).mpr (d.move d.highest d.active hX nX hx nx)⟩

theorem Volume.loss_pos (b : Volume H μ α θ) (d : Setting H Y μ α θ) (cut : 1 < θ) :
    0 < b.loss := by
  obtain ⟨u,hu,he,ne⟩ := first_lowering d
  by_contra! hz
  have zero (a : Fin b.size) : b.defect a = 0 :=
    Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := b.defect) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ a)).trans hz)
  let A := step H μ α θ
  have sub : positivePart H μ α θ ≤ Cut.band A (Ici θ) := by
    rw [← frame_basis b.basis]
    apply frame_le
    intro a
    refine Cut.in_band (r := amount θ (b.layer a) (b.defect a)) ?_ (d.word (b.word a))
    rw [amount,zero,mem_Ici]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) (b.layer a)]
  have he' : u ∈ positivePart H μ α θ := ⟨hu,Cut.in_band (sub_pos.mpr cut) he⟩
  exact ne (Submodule.disjoint_def.mp (Cut.band_disjoint A (Iio_disjoint_Ici le_rfl)) u
    (Cut.in_band (sub_lt_self _ zero_lt_one) he) (sub he'))

end QINilpotent.PaperII.WallVolume
