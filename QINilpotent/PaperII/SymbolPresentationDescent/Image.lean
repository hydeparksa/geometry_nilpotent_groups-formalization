module

public import QINilpotent.PaperII.SymbolPresentationPeaks.Test

/-! Testing membership in a Lie ideal one homogeneous degree at a time. -/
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
    {H : Stratified e D i c} {j k r q : ℕ}
    {u v : V}
    {A : L →L[ℝ] L} {X B P : V →L[ℝ] V}
variable {x' y' : Vec L} {u' v' : Vec V}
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
variable {η : Axes (fullGroup H.horizontal) T U → ℝ}
variable {u₁ v₁ : Vec M} {l : Dual ℂ (Vec M)}
open Stratified
variable {f g z : Free (Vec V)} {P₁ : Gauge H 1} {B₂ : Vec (Chain L 2)} {C₃ : Vec (Chain L 3)}
variable {x y : Vec V} {s : ℂ}

variable {J₀ : LieIdeal ℂ (Free (Vec V))}


def Stable (H : Stratified e D i c) (J : LieIdeal ℂ (Free (Vec V))) :=
  ∀ X ∈ semisimpleC (fullGroup H.horizontal), ∀ f ∈ J, freeAction H X f ∈ J

def WithoutFixed (H : Stratified e D i c) (J : LieIdeal ℂ (Free (Vec V))) :=
  ∀ f, (∀ X ∈ semisimpleC (fullGroup H.horizontal), freeAction H X f ∈ J) → f ∈ J

noncomputable def image (H : Stratified e D i c) (J : LieIdeal ℂ (Free (Vec V))) (q : ℕ) :=
  (J.toSubmodule.comap (source H q).subtype).map (smaller H q).mkQ

theorem image_stable (a : Stable H J₀) (m : X' ∈ semisimpleC (fullGroup H.horizontal))
    {z : Relations H q} (t : z ∈ image H J₀ q) :
    relAction H q (mem_algebra (closed_full H) m) z ∈ image H J₀ q := by
  obtain ⟨f,u,rfl⟩ := t
  exact ⟨_,a _ m f.val u,(relAction_mk H (mem_algebra (closed_full H) m) f).symm⟩

omit [FiniteDimensional ℝ L] in
theorem lower_brackets (ih : ∀ j < q, source H j ≤ J₀.toSubmodule)
    (t : f ∈ part (Vec V) q) (u : f ∈ brackets H) : f ∈ J₀ := by
  rw [← proj_on t]
  apply proj_brackets u q J₀.toSubmodule
  intro j k v x a y b
  by_cases z : j = 0
  · rw [z,part_zero,Submodule.mem_bot] at a
    rw [a,zero_lie];exact Submodule.zero_mem _
  exact J₀.lie_mem (ih k (by omega) b)

omit [FiniteDimensional ℝ L] in
theorem mem_image (ih : ∀ j < q, source H j ≤ J₀.toSubmodule)
    (z : source H q) : (smaller H q).mkQ z ∈ image H J₀ q ↔ z.val ∈ J₀ := by
  constructor
  · rintro ⟨w,u,e⟩
    have l : z.val - w.val ∈ brackets H := (Submodule.Quotient.eq (smaller H q)).mp e.symm
    have d := lower_brackets ih (Submodule.sub_mem _ z.property.2 w.property.2) l
    have m := J₀.toSubmodule.add_mem d (show w.val ∈ J₀ from u)
    rw [sub_add_cancel] at m
    exact m
  exact fun v => ⟨z,v,rfl⟩

theorem image_fixed (a : WithoutFixed H J₀) (ih : ∀ j < q, source H j ≤ J₀.toSubmodule)
    (z : Relations H q) (t : ∀ X, ∀ h : X ∈ semisimpleC (fullGroup H.horizontal),
      relAction H q (mem_algebra (closed_full H) h) z = 0) : z ∈ image H J₀ q := by
  obtain ⟨v,rfl⟩ := (smaller H q).mkQ_surjective z
  refine (mem_image ih v).mpr (a _ ?_)
  intro X b
  apply (mem_image ih (sourceAction H q (mem_algebra (closed_full H) b) v)).mp
  rw [← relAction_mk,t _ b]
  exact Submodule.zero_mem _

end SymbolComplex.Presentation

end QINilpotent.PaperII
