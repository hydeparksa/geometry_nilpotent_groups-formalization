module

public import QINilpotent.PaperII.MarkedPath.Contact

/-! The simple path continues when there is precisely one new neighbour across a single bond. -/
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
    {ι κ : Type*}
    {ρ ψ τ ζ : T →ₗ[ℝ] ℝ} {a b₀ p q : ℕ}
namespace Stem
variable (s : Stem M D μ α J γ η)
include s

theorem advance (b₁ : β ∈ nodes M D) (n : β ∉ J) (e : Bond γ β 1 1)
    (alone : ∀ δ ∈ nodes M D, δ ∉ J → δ (sharp T γ) < 0 → δ = β) :
    Stem M D μ α (insert β J) β (η+β) := by
  have p := s.other b₁ (s.free n)
  have l := s.same b₁ e
  have t := s.inner_tip b₁ n e
  rw [Nat.cast_one,neg_one_mul] at t
  have o (δ) (v : δ ∈ nodes M D) (w : δ ∉ insert β J) : γ (sharp T δ) = 0 := by
    have d : δ ≠ β := fun h => w (.inl h)
    have u : δ ∉ J := fun h => w (.inr h)
    have h : δ ≠ γ := fun r => u (r.symm ▸ s.tip)
    rw [sharp_symm]
    exact (nonpos s.toChamber v s.end_node h).eq_of_not_lt (fun z => d (alone _ v u z))
  refine ⟨s.toSole,insert_subset b₁ s.subset,mem_insert_of_mem _ s.start,mem_insert _ _,
    ?_,insert_full s.full β,s.simple_root b₁ n e,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro δ (rfl|m)
    · exact l
    exact s.lengths _ m
  · have a : η (sharp T η) = 2 * factor α := by rw [← s.length]; unfold factor; ring
    have b : β (sharp T β) = 2 * factor α := by rw [← l]; unfold factor; ring
    rw [factor,map_add,LinearMap.add_apply,map_add,map_add,sharp_symm η β,t,a,b]
    ring
  · rw [map_add,map_add,s.price,p,add_zero]
  · have z : β (sharp T β) = 2 * factor α := by rw [← l]; unfold factor; ring
    rw [LinearMap.add_apply,p,z,sharp_symm η β,t]
    ring
  · intro δ m k
    have r := (mem_insert_iff.mp m).resolve_left k
    rw [LinearMap.add_apply]
    by_cases h : δ = γ
    · subst δ; rw [s.last,s.unit_pair e]; ring
    rw [s.rest _ r h,sharp_symm β δ,s.closed_off _ r h _ b₁ n,add_zero]
  · intro δ m k ρ v w
    have r := (mem_insert_iff.mp m).resolve_left k
    by_cases h : δ = γ
    · subst δ; exact o _ v w
    exact s.closed_off _ r h _ v (fun a => w (.inr a))
  · intro δ v w
    rw [LinearMap.add_apply,s.contact _ v (fun a => w (.inr a)),o _ v w,zero_add]
  · intro h; exact (s.free n h).elim
  intro _
  refine ⟨γ,mem_insert_of_mem _ s.tip,e.flip,fun h => ?_⟩
  rw [s.initial h,pair_comm]

end Stem

end QINilpotent.PaperII.Higher
