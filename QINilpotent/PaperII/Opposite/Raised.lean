module

public import QINilpotent.PaperII.Opposite.Detection

/-! An opposite line reached by raising cannot pair with the highest line to give a trivial quotient. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne LastLowering
open scoped Submodule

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
namespace Spectrum
variable (s₀ : Spectrum d m)
include s₀

theorem lower_zero (p : InternalZero d.matrix a) (j : 0 < a none)
    (u : z ∈ s₀.fibre a) (k : s₀.singular z) (o : ι) : s₀.down o z = 0 := by
  have t := s₀.sizes j u o
  rw [p o,Int.cast_zero,zero_mul,sub_zero,k o,norm_zero] at t
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (s₀.down o z)])

theorem top_raised (f : Frame (fullGroup H.horizontal) Y μ x) (o : ι) :
    ((s₀.down o)†) (s₀.embed x) = 0 := by
  rw [down,← m.ρ.d_adj,s₀.on_first (d.raising o).1,
    Wall.raise_zero d.toChamber d.highest (d.node o).1.1 (d.lowering o).1 f.top,map_zero]

theorem detected_raised (f : Frame (fullGroup H.horizontal) Y μ x) (j : a none = (n:ℤ)+2)
    (p : InternalZero d.matrix a) (t : s₀.present b) (k : 0 < Serre.mark d.matrix (some o) b)
    (e : b - Serre.unit (some o) = a - Serre.unit none)
    (r : Serre.RealDegree d.matrix (a - Serre.unit none)) : s₀.Detected a := by
  obtain ⟨y,h,v⟩ := (Submodule.ne_bot_iff _).mp t.2
  have u := s₀.shift_up t.1 h o
  have w := s₀.ascend t.1 h v k
  have g := s₀.support.up t k
  rw [e] at u g
  have l := s₀.line_of_real g r
  intro z a₁ a₂
  refine s₀.from_opposite f a₂ j a₁ ?_
  intro r₀ m₀
  obtain ⟨c,b₀⟩ := exists_smul_eq_of_finrank_eq_one l
    (x := (⟨_,u⟩ : s₀.fibre (a - Serre.unit none))) (fun b => w (congrArg Subtype.val b)) ⟨r₀,m₀⟩
  have q : c • ((s₀.down o)†) y = r₀ := congrArg Subtype.val b₀
  have d₀ := s₀.product_rule (d.raising o).1 (s₀.embed x) y
  rw [m.ρ.d_adj] at d₀
  change ((s₀.down o)†) _ = s₀.product (((s₀.down o)†) _) _ + s₀.product _ (((s₀.down o)†) _) at d₀
  rw [s₀.top_raised f,map_zero,LinearMap.zero_apply,zero_add] at d₀
  rw [← q,map_smul,real_inner_smul_left,← d₀,ContinuousLinearMap.adjoint_inner_left,
    s₀.lower_zero p (by omega) a₁ a₂,inner_zero_right,mul_zero]

end Spectrum

end QINilpotent.PaperII.Higher
