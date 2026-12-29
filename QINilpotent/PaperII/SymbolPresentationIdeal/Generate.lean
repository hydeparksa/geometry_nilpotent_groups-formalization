module

public import QINilpotent.PaperII.SymbolPresentationIdeal.Grade

/-! Homogeneous lifts of generating relations generate the entire ideal by induction on degree. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex.Presentation
open SymbolTest Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped TensorProduct ComplexConjugate RealInnerProductSpace InnerProduct ContDiff

universe uv
variable {G L : Type*} {V : Type uv} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {n j k r q : ℕ}
    {u v : V} {C : Chain L n} {B : Chain L (n+1)}
    {A : L →L[ℝ] L} {X B P : V →L[ℝ] V}
variable {x' y' : Vec L} {u' v' : Vec V} {C' : Vec (Chain L n)} {B' : Vec (Chain L (n+1))}
    {α : Dual ℂ (Vec L)} {ξ : Dual ℂ (Vec V)}
variable {E J : Type*} [AddCommMonoid E] [Module ℝ E] [Module.Finite ℝ E]
    [AddCommMonoid J] [Module ℝ J] [Module.Finite ℝ J]
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {G₀ : Subgroup (V ≃ₗ[ℝ] V)} {u₀ : (V →L[ℝ] V) → End ℝ E}
    {X' Y' : Vec (V →L[ℝ] V)}
variable {ι : Type*} {σ θ κ δ ν μ : ι → ℝ}
variable {K : ChamberC H ι} {ρ : Dual ℂ (Vec V)} {R : Cohomology H 1 q M}
variable {T U : Submodule ℝ (V →L[ℝ] V)} {Y : T}
    {χ ψ : T →ₗ[ℝ] ℝ}
variable {Γ : ChamberC H (Axes (fullGroup H.horizontal) T U)}
    {β γ : Axes (fullGroup H.horizontal) T U → ℝ}
variable {F A' Z W : V →L[ℝ] V}
variable {d : Aligned H Y U}
variable {η : Axes (fullGroup H.horizontal) T U → ℝ} {a : Adjusts d F}
variable {u₁ v₁ : Vec M} {l : Dual ℂ (Vec M)}
open Stratified
variable {f g z : Free (Vec V)} {P₁ : Gauge H 1} {B₂ : Vec (Chain L 2)} {C₃ : Vec (Chain L 3)}

omit [FiniteDimensional ℝ L]

theorem proj_brackets (h : f ∈ brackets H) (q : ℕ) (S : Submodule ℂ (Free (Vec V)))
    (m : ∀ j k, j+k = q → ∀ u ∈ part (Vec V) j, ∀ v ∈ source H k, ⁅u,v⁆ ∈ S) :
    proj _ q f ∈ S := by
  rw [mem_brackets] at h
  induction h using Submodule.span_induction with
  | zero => rw [map_zero];exact S.zero_mem
  | add _ _ _ _ p t => rw [map_add];exact S.add_mem p t
  | smul _ _ _ t => rw [map_smul];exact S.smul_mem _ t
  | mem _ v =>
    obtain ⟨x,y,t,rfl⟩ := v
    obtain ⟨n,r⟩ := (finite_sum x).exists
    obtain ⟨l,s⟩ := (finite_sum y).exists
    rw [← r,← s,sum_lie,map_sum]
    refine S.sum_mem (fun j _ => ?_)
    rw [lie_sum,map_sum]
    refine S.sum_mem (fun k _ => ?_)
    have b := part_bracket (proj_mem j x) (proj_mem k y)
    by_cases e : j+k = q
    · rw [← e,proj_on b]
      exact m j k e _ (proj_mem j x) _ (proj_source t k)
    rw [proj_off b e]
    exact S.zero_mem

theorem proj_smaller (h : f ∈ brackets H) (q : ℕ) : proj _ q f ∈ brackets H :=
  proj_brackets h q (brackets H).toSubmodule (fun _ _ _ _ _ _ a => bracket_mem a.1 _)

theorem ideal_le_of_lifts (J : LieIdeal ℂ (Free (Vec V)))
    (m : ∀ q (y : Relations H q), ∃ x : source H q, x.val ∈ J ∧ (smaller H q).mkQ x = y) :
    ideal H ≤ J := by
  have t (q : ℕ) : source H q ≤ J.toSubmodule := by
    induction q using Nat.strong_induction_on with
    | ind q ih =>
      intro x v
      obtain ⟨u,b,e⟩ := m q ((smaller H q).mkQ ⟨x,v⟩)
      have s : u.val - x ∈ brackets H := (Submodule.Quotient.eq (smaller H q)).mp e
      have z := proj_brackets s q J.toSubmodule (by
        intro j k y w a t h
        by_cases f : j = 0
        · rw [f,part_zero,Submodule.mem_bot] at a
          rw [a,zero_lie];exact Submodule.zero_mem _
        exact J.lie_mem (ih k (by omega) h))
      rw [map_sub,proj_on u.property.2,proj_on v.2] at z
      simpa only [sub_sub_cancel] using J.toSubmodule.sub_mem b z
  intro u v
  exact components J.toSubmodule (fun j => t j (proj_source v j))

theorem lifted_generators (s : ∀ q, Relations H q → source H q)
    (h : ∀ q z, (smaller H q).mkQ (s q z) = z) :
    LieSubmodule.lieSpan ℂ (Free (Vec V)) {x | ∃ q z, (s q z).val = x} = ideal H := by
  apply le_antisymm
  · apply LieSubmodule.lieSpan_le.mpr
    rintro _ ⟨q,z,rfl⟩
    exact (s q z).property.1
  apply ideal_le_of_lifts
  intro q z
  exact ⟨s q z,LieSubmodule.subset_lieSpan ⟨q,z,rfl⟩,h q z⟩

end SymbolComplex.Presentation

end QINilpotent.PaperII
