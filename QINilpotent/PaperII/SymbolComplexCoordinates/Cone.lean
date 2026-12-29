module

public import QINilpotent.PaperII.SymbolComplexCoordinates.Independent

/-! The loss order is the coefficientwise order in the absolute simple roots. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex
open SymbolTest Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped TensorProduct ComplexConjugate RealInnerProductSpace InnerProduct ContDiff

universe uv
variable {G L : Type*} {V : Type uv} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {n j k r q : ℕ}
    {x y : L} {u v : V} {C : Chain L n} {B : Chain L (n+1)}
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {X Y : V →L[ℝ] V}
variable {x' y' : Vec L} {u' v' : Vec V} {C' : Vec (Chain L n)} {B' : Vec (Chain L (n+1))}
    {α : Dual ℂ (Vec L)} {ξ : Dual ℂ (Vec V)}
variable {E J : Type*} [AddCommMonoid E] [Module ℝ E] [Module.Finite ℝ E]
    [AddCommMonoid J] [Module ℝ J] [Module.Finite ℝ J]
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {G₀ : Subgroup (V ≃ₗ[ℝ] V)} {u₀ : (V →L[ℝ] V) → End ℝ E}
    {X' Y' : Vec (V →L[ℝ] V)}
variable {ι : Type*} {σ θ κ δ ν μ : ι → ℝ}
variable {K : ChamberC H ι} {ρ : Dual ℂ (Vec V)} {R : Cohomology H n q M}
namespace ChamberC
variable {β γ : ι → ℝ} {Z' : Vec (V →L[ℝ] V)}
    (p : PolarGroup (fullGroup H.horizontal)) (h : K.Hermitian)

noncomputable def combine (K : ChamberC H ι) : (K.Node → ℕ) →+ (ι → ℝ) where
  toFun r := ∑ b, r b • b.val
  map_zero' := by simp
  map_add' r s := by simp [add_smul,Finset.sum_add_distrib]

theorem combine_single [DecidableEq K.Node] (b : K.Node) :
    K.combine (Pi.single b 1) = b.val := by
  simp [combine,Pi.single_apply]

theorem combine_mem (r : K.Node → ℕ) : K.combine r ∈ K.cone :=
  K.cone.sum_mem (fun b _ => K.cone.nsmul_mem (AddSubmonoid.subset_closure b.2.1) (r b))

theorem cone_iff : δ ∈ K.cone ↔ ∃ r, K.combine r = δ := by
  classical
  constructor
  · rw [K.simple_cone]
    intro t
    induction t using AddSubmonoid.closure_induction with
    | mem a w => exact ⟨_,combine_single (⟨a,w⟩ : K.Node)⟩
    | zero => exact ⟨0,map_zero _⟩
    | add a b _ _ ha hb =>
      obtain ⟨r,rfl⟩ := ha
      obtain ⟨s,rfl⟩ := hb
      exact ⟨r+s,map_add _ _ _⟩
  rintro ⟨r,rfl⟩
  exact combine_mem r

include p h

theorem combine_injective : Function.Injective K.combine := by
  intro r s t
  have v := Fintype.linearIndependent_iffₛ.mp (simple_independent p h)
    (fun b => (r b : ℝ)) (fun b => (s b : ℝ))
  simp only [Nat.cast_smul_eq_nsmul] at v
  exact funext fun b => Nat.cast_injective (R := ℝ) (v t b)

theorem coefficientwise (r s : K.Node → ℕ) :
    K.combine r - K.combine s ∈ K.cone ↔ ∀ b, s b ≤ r b := by
  rw [cone_iff]
  constructor
  · rintro ⟨t,a⟩ b
    have d := sub_eq_iff_eq_add.mp a.symm
    rw [← map_add] at d
    rw [combine_injective p h d,Pi.add_apply]
    exact Nat.le_add_left _ _
  intro t
  have d : r = (r - s) + s := funext fun b => (Nat.sub_add_cancel (t b)).symm
  exact ⟨r-s,eq_sub_iff_add_eq.mpr (by rw [← map_add,d.symm])⟩

theorem Simple.split (v : K.Simple δ) (a : β ∈ K.cone) (b : γ ∈ K.cone) (e : δ = β+γ) :
    β = 0 ∨ γ = 0 := by
  classical
  obtain ⟨r,rfl⟩ := cone_iff.mp a
  obtain ⟨s,rfl⟩ := cone_iff.mp b
  let i : K.Node := ⟨δ,v⟩
  have u : r+s = Pi.single i 1 :=
    combine_injective p h (by rw [map_add,combine_single]; exact e.symm)
  have f (j : K.Node) := congrFun u j
  simp only [Pi.add_apply,Pi.single_apply] at f
  have g := f i
  rw [ite_eq_left rfl] at g
  rcases Nat.eq_zero_or_pos (r i) with t|t
  · left
    have z : r = 0 := by
      ext j
      by_cases d : j = i
      · exact d ▸ t
      have m := f j
      rw [ite_eq_right d] at m
      exact Nat.eq_zero_of_add_eq_zero_right m
    rw [z,map_zero]
  right
  have z : s = 0 := by
    ext j
    by_cases d : j = i
    · subst j
      change s i = 0
      omega
    have m := f j
    rw [ite_eq_right d] at m
    exact Nat.eq_zero_of_add_eq_zero_left m
  rw [z,map_zero]

end ChamberC

end SymbolComplex

end QINilpotent.PaperII
