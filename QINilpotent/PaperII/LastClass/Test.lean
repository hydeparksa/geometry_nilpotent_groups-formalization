module

public import QINilpotent.PaperII.LastClass.Frame

/-! The last neutral bivector supplies the missing long-line character in even weight. -/
@[expose] public section
namespace QINilpotent.PaperII.LastClass
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open WallSpectrum DoubleWall Edge WallVolume WallClass LastCut LastLowering

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {a : V ≃ₗ[ℝ] V} {A B : L →L[ℝ] L} {n j k s : ℕ} {u v : L} {θ : ℝ}
    {p : Fin s → L} {w : Fin s → ℝ} {N : Submodule ℝ L}
    {b : Volume H μ α 2}
    {U R₀ : V →L[ℝ] V}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L} {z z' : W}

theorem bivector_test (d : Last H Y μ α b n) (χ : LongCharacter d.next)
    (a : Volume H μ α (cut n)) (m : Model H W) (τ : Turn (fullGroup H.horizontal) Y μ α U) :
    positiveTest H (fullGroup H.horizontal) := by
  let N := zeroPart H μ α (cut n)
  let q := Section.project m N
  let f := standard (Section.space m N)
  let J := extend H U
  let C := bivector f q J
  have h : ∀ x, q x ∈ N := Section.mem m N
  have g : ∀ y ∈ N, J y ∈ N := τ.neutral d.next
  have hc : C ∈ part N 2 := supported f h g
  have nc : C ≠ 0 := by
    refine nonzero f (fun x => d.square τ (h x)) ?_
    obtain ⟨y,hy,ny⟩ := neutral_nonzero d
    obtain ⟨x,hx⟩ := Section.onto m N y hy
    exact ⟨x,hx.trans_ne ny⟩
  have z : ∀ ⦃u⦄, u ∈ N → ∀ ⦃v⦄, v ∈ N → e.ad u v = 0 :=
    fun _ hu _ hv => d.abelian hu hv
  have cy : C ∈ cyclesOn H N 2 := ⟨hc,abelian_boundary H z hc⟩
  have live : C ∉ boundsOn H N 2 := by
    rintro ⟨D,hD,eq⟩
    exact nc (eq.symm.trans (abelian_boundary H z hD))
  refine a.suffices_class d.toActivePair d.next d.strict cy live (weight f H h g d.degree)
    (k := 2*n+1 + (2*n+1)) ?_ ((d.even_after a).add ⟨n+1,rfl⟩) ?_
  · have eq := sub_eq_zero.mp (last_zero n)
    rw [Nat.cast_add,add_mul,eq,Nat.cast_add (2*n+1)]
  intro X r
  obtain ⟨R,o,k⟩ := Section.action m N r.normal.orthogonal (r.neutral d.next)
  exact transform o k (fun x => d.conjugate τ χ r (h x))

theorem second_cut (d : Last H Y μ α b n) : positiveTest H (fullGroup H.horizontal) := by
  obtain ⟨a⟩ := volume_exists d.next
  rcases dichotomy d.toActivePair d.next with t|t
  · exact unit_test d.toActivePair d.next d.strict a (d.even_after a) t
  obtain ⟨U,τ⟩ := turn_exists d.toActivePair d.long_line
  obtain ⟨W,ng,ip,fd,⟨m⟩⟩ := model_exists d.polar
  exact bivector_test d t a m τ

theorem active_pair (d : ActivePair (fullGroup H.horizontal) Y μ α)
    (a : α ∈ nodes (fullGroup H.horizontal) Y) : positiveTest H (fullGroup H.horizontal) := by
  have s : Setting H Y μ α 2 := ⟨d.toGenerated,a,by norm_num,by linarith [d.four]⟩
  obtain ⟨b⟩ := volume_exists s
  rcases first_cut d a b with p|p
  · exact p
  obtain ⟨n,h⟩ := last_exists p
  exact second_cut h

end QINilpotent.PaperII.LastClass
