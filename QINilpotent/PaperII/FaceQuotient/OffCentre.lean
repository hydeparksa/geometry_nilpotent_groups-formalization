module

public import QINilpotent.PaperII.FaceQuotient.Split

/-! The only possible kernel lies at the zero internal weight and is killed by all ordinary generators. -/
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

def relations (A : Datum (Option ι)) (a : Option ι → ℤ) :
    Submodule ℝ (Positive ℝ A) where
  carrier := {u | u ∈ slice ℝ A a ∧ ∀ i, ⁅gen ℝ A (some i),u⁆ = 0}
  zero_mem' := ⟨Submodule.zero_mem _,fun _ => lie_zero _⟩
  add_mem' := fun h k => ⟨Submodule.add_mem _ h.1 k.1,fun i => by
    rw [lie_add,h.2 i,k.2 i,add_zero]⟩
  smul_mem' := fun t _ h => ⟨Submodule.smul_mem _ _ h.1,fun i => by
    rw [lie_smul,h.2 i,smul_zero]⟩

namespace Spectrum
variable {s₀ : Spectrum d m} {v₁ v₂ : Positive ℝ d.matrix}
    {k₁ : ℤ}

namespace FaceMap
variable (p : s₀.FaceMap x)
include p

theorem off (g : Covered d.matrix s₀.present k₁ a) (k : 0 < k₁)
    (t : b none = k₁) (n : b ≠ a) (h : v₁ ∈ slice ℝ d.matrix b)
    (z : p.map v₁ = 0) : v₁ = 0 := by
  by_contra v
  have r : slice ℝ d.matrix b ≠ ⊥ := (Submodule.ne_bot_iff _).mpr ⟨_,h,v⟩
  obtain ⟨w,u⟩ := g t ⟨k.trans_eq t.symm,r⟩ n
  exact Placement.on_line p.map (p.survives w) (u.dimension ℝ (piece_nonneg r)) h v z

theorem kernel_le (g : Covered d.matrix s₀.present k₁ a) (k : 0 < k₁)
    (m : v₁ ∈ layer ℝ d.matrix none k₁) (u : p.map v₁ = 0) :
    v₁ ∈ relations d.matrix a := by
  refine p.separate k m u _ ?_
  intro b t v h z
  by_cases n : b = a
  · subst b
    refine ⟨h,fun o => ?_⟩
    refine p.off g k (b := a + unit (some o)) (by simp [unit,t]) ?_ (raise_mem _ h) ?_
    · intro l
      have l' := congrFun l (some o)
      simp [unit] at l'
    rw [p.action k (slice_layer h t),z,map_zero]
  rw [p.off g k t n h z]
  exact Submodule.zero_mem _

end FaceMap
end Spectrum

end QINilpotent.PaperII.Higher
