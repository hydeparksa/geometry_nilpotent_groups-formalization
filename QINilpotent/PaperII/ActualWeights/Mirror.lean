module

public import QINilpotent.PaperII.ActualWeights.Sizes

/-! Simple reflections in the lattice are implemented by actual half-turns in the compact group. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne LastLowering
open scoped Submodule

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Y Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {S J I : Set (T →ₗ[ℝ] ℝ)}
    {E F : Submodule ℝ V} {H : T} {r : ℝ}
    {b : ℕ}
    {ι κ : Type*} {j l k₀ : ι}
namespace Listing
variable (d : Listing M D μ ι)
variable [DecidableEq ι] [Fintype ι] {a b₁ : Option ι → ℤ}

omit [DecidableEq ι] in
theorem multiple (a : Option ι → ℤ) (t : ℤ) :
    d.character (t • a) = (t:ℝ) • d.character a := by
  simp only [character,loss,combination,Pi.smul_apply,zsmul_eq_mul,Int.cast_mul,
    smul_sub,Finset.smul_sum,smul_smul,Int.cast_id]

theorem reflection (a : Option ι → ℤ) (o : ι) :
    d.character (Serre.reflect d.matrix (some o) a) = mirror (d.root o) (d.character a) := by
  rw [Serre.reflect,d.add,d.multiple,d.single,smul_neg,mirror,d.label_mark,Int.cast_neg,
    sub_eq_add_neg]

end Listing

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
    {a b : Option ι → ℤ} {o l : ι} {z w : W} {P : Submodule ℝ W}
namespace Spectrum
variable (s₀ : Spectrum d m)
include s₀

theorem turn (p : 0 < a none) (h : z ∈ s₀.fibre a) (o : ι) :
    m.ρ.act (weyl (d.lower o)) z ∈ s₀.fibre (Serre.reflect d.matrix (some o) a) := by
  obtain ⟨n,k⟩ : ∃ n : ℕ, a none = (n:ℤ)+1 := ⟨(a none-1).toNat,by omega⟩
  apply s₀.identify (n := n) (by simp [Serre.reflect,Serre.unit,k])
  · have u := (alg (fullGroup H.horizontal)).sub_mem (d.lowering o).1.1 (d.raising o).1
    have g : m.ρ.d (d.lower o - (d.lower o)†) ∈ preserving (s₀.level n) :=
      fun _ w => s₀.stable u ((preserving d.face).sub_mem (d.lower_face o) (d.raise_face o)) w
    rw [weyl,m.ρ.line d.closed u]
    exact preserves_flow g _ _ (s₀.in_level k h)
  rw [d.reflection,← (d.lowering o).twist d.toChamber (d.ne o)]
  exact Rep.twist d.torus d.closed _ (s₀.character p h)

end Spectrum

end QINilpotent.PaperII.Higher
