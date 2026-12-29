module

public import QINilpotent.PaperII.FaceQuotient.OffCentre

/-! The exact kernel is intrinsic to the augmented diagram and its central multidegree. -/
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
open Serre
namespace Spectrum
variable {s₀ : Spectrum d m} {v₁ v₂ : Positive ℝ d.matrix}
    {k₁ : ℤ}


structure FaithfulOff (s₀ : Spectrum d m) (k : ℤ) (a : Option ι → ℤ) : Prop where
  positive : 0 < k
  cover : Covered d.matrix s₀.present k a
  zero : InternalZero d.matrix a
  detected : s₀.Detected a

theorem Contents.faithful {R : Finset (ι → ℤ)} (c : s₀.Contents n a R j k)
    (v : Covered d.matrix s₀.present k₁ a) (l : 0 < k₁) : s₀.FaithfulOff k₁ a :=
  ⟨l,v,c.table.centre,c.detected⟩

theorem faithful_spin (s₀ : Spectrum d m) (v : Covered d.matrix s₀.present 1 0) :
    s₀.FaithfulOff 1 0 := by
  refine ⟨one_pos,v,fun o => by simp [mark],?_⟩
  intro z h _
  by_contra n
  exact piece_ne_zero (s₀.occurs (s₀.active_iff.mp
    ((Submodule.ne_bot_iff _).mpr ⟨z,h,n⟩))) rfl

namespace FaceMap
variable (p : s₀.FaceMap x)
include p

theorem annihilates (g : s₀.FaithfulOff k₁ a) (h : v₁ ∈ layer ℝ d.matrix none k₁)
    (u : v₁ ∈ relations d.matrix a) : p.map v₁ = 0 := by
  by_cases j : a none = k₁
  · have l := g.positive.trans_eq j.symm
    have r := p.graded l u.1
    apply g.detected _ r
    intro o
    have f := p.action g.positive h o
    rw [u.2 o,map_zero] at f
    have e := s₀.sizes l r o
    rw [← f,norm_zero,g.zero o,Int.cast_zero,zero_mul,sub_zero] at e
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (((s₀.down o)†) (p.map v₁))])
  have t := (Serre.direct (K := ℝ) d.matrix).disjoint_biSup 
    (show a ∉ {b : Option ι → ℤ | b none = k₁} from j)
  have g₁ : v₁ ∈ ⨆ b ∈ {b : Option ι → ℤ | b none = k₁}, slice ℝ d.matrix b := by
    refine block_le (p := fun b => b none = k₁) ?_ h
    intro b k
    exact le_iSup₂ (f := fun b (_ : b ∈ {b : Option ι → ℤ | b none = k₁}) =>
      slice ℝ d.matrix b) b k
  have w : v₁ = 0 := (Submodule.disjoint_def.mp t) _ u.1 g₁
  rw [w,map_zero]

theorem kernel (g : s₀.FaithfulOff k₁ a) (h : v₁ ∈ layer ℝ d.matrix none k₁) :
    p.map v₁ = 0 ↔ v₁ ∈ relations d.matrix a :=
  ⟨p.kernel_le g.cover g.positive h,p.annihilates g h⟩

end FaceMap
end Spectrum

end QINilpotent.PaperII.Higher
