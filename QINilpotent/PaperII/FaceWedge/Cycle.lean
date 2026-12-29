module

public import QINilpotent.PaperII.FaceWedge.Horizontal

/-! The positive volume with its neutral factor is a highest cycle and is not a boundary on the face. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne LastLowering
open scoped Submodule
open Cut WallClass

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
    {s₀ : Spectrum d m}
namespace Selection
variable (v₀ : Selection s₀ p F₀)
include v₀

theorem nonnegative : 0 ≤ total F₀ none := by
  rw [total,Finset.sum_apply]
  exact Finset.sum_nonneg fun a h => (v₀.active ⟨a,h⟩).1.le

theorem cycle (u : Seed d p a C) (k : 0 ≤ a none) :
    ∃ B : Chain L (n + finrank ℝ (d.plus p)),
      SimpleCycle H Y μ (Set.range d.root) ((total F₀+a) none).toNat (d.loss (total F₀+a)) B := by
  obtain ⟨_,r⟩ := d.realises p
  obtain ⟨b,w,h⟩ := Neutral.resolve r (s₀.diagonal_cut p) (closed_algebraSpan H.smooth)
  refine ⟨pile n ((d.plus p).subtype ∘ b) C,?_,?_,?_,?_,?_⟩
  · exact ((h.cycles H n).ge (Submodule.mem_map_of_mem u.cycle)).1
  · exact fun g => u.live ((h.reflects H u.cycle.1).mp g)
  · intro r hr
    rw [(v₀.graded hr).on_pile,u.degree r hr,map_smul,smul_smul,← pow_add,
      Pi.add_apply,Int.toNat_add v₀.nonnegative k]
  · intro Z
    have e : (((total F₀ + a) none).toNat:ℝ) = ((total F₀+a) none:ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ (total F₀+a) none from
        add_nonneg v₀.nonnegative k)
    rw [(v₀.torus Z).on_pile,u.eigen,map_smul,smul_smul,← Real.exp_add,← LinearMap.add_apply,
      ← d.add,e]
    rfl
  · rintro _ ⟨o,rfl⟩
    exact ⟨d.lower o,d.lowering o,fun t => by
      rw [(v₀.raising o t).on_pile,one_smul,u.highest]⟩

end Selection

end QINilpotent.PaperII.Higher
