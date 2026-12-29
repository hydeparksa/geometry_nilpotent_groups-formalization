module

public import QINilpotent.PaperII.LastCut.Determinant

/-! The determinant of horizontal negation measures the parity of the Carnot degree. The even-dimensional neutral space does not change it. -/
@[expose] public section
namespace QINilpotent.PaperII.LastCut
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open WallSpectrum DoubleWall Edge WallVolume WallClass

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
    {b : Volume H μ α 2}

theorem minus_one_layer (H : Stratified e D i c) (hu : u ∈ stratum e i n) :
    extend H (-1) u = (-1:ℝ)^(n+1) • u := by
  have neg := extend_eq (Face.negation H)
  change extend H (-1) = _ at neg
  rw [neg,Face.signed_layer H _ hu]

theorem sign_degree (s : Setting H Y μ α θ) (a : Volume H μ α θ) :
    (Member.minus_one H Y α).orient s = (-1:ℝ)^a.degree := by
  exact diag_det a.basis _ _ (fun j => a.layer j + 1)
    (fun j => Subtype.ext (minus_one_layer H (a.word j).degree))

theorem Last.even_after (d : Last H Y μ α b n) (a : Volume H μ α (cut n)) :
    Even a.degree := by
  obtain ⟨U,t⟩ := turn_exists d.toActivePair d.long_line
  have q := d.even_rank t
  let m := Member.minus_one H Y α
  let J := (extend H (-1)).toLinearMap.restrict (m.neutral d.next)
  have f : J = ((-1:ℝ)^(n+1)) • (1 : Module.End ℝ (zeroPart H μ α (cut n))) :=
    LinearMap.ext fun v => Subtype.ext (minus_one_layer H (d.degree v.property))
  have g : LinearMap.det J = 1 := by
    rw [f,LinearMap.det_smul,map_one,mul_one,← pow_mul,(q.mul_left _).neg_one_pow]
  have k : Disjoint (positivePart H μ α (cut n)) (zeroPart H μ α (cut n)) :=
    (Cut.band_disjoint _ (Ioi_disjoint_Iic le_rfl)).mono inf_le_right
      (inf_le_right.trans (Cut.in_band le_rfl))
  have e : m.orient d.setting = m.orient d.next * LinearMap.det J :=
    split_det d.split k (extend H (-1)) (m.onPositive d.next) J
      (m.onPositive d.setting) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  unfold m at e
  rw [sign_degree d.setting b,sign_degree d.next a,d.even.neg_one_pow,g,mul_one] at e
  rcases Nat.even_or_odd a.degree with p|p
  · exact p
  rw [p.neg_one_pow] at e
  norm_num at e

end QINilpotent.PaperII.LastCut
