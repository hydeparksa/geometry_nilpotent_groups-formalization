module

public import QINilpotent.PaperII.RankFixed.Dual

/-! Removing the sign on the highest line. The resulting group acts faithfully on the parameters. -/
@[expose] public section
namespace QINilpotent.PaperII.RankOne
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul Cut LastLowering

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Y Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}
    {F : V →L[ℝ] V}
open WallVolume WallSpectrum

structure Summit (M : Subgroup (V ≃ₗ[ℝ] V)) (D : T) (μ : T →ₗ[ℝ] ℝ) (x : V)
    : Prop extends Generated M D μ where
  line : finrank ℝ (hSpace T μ) = 1
  top : x ∈ hSpace T μ
  unit : ‖x‖ = 1

namespace Summit
variable (h : Summit M D μ x)
include h

theorem nonzero : x ≠ 0 := norm_ne_zero_iff.mp (by rw [h.unit]; exact one_ne_zero)

theorem scalar (a : y ∈ hSpace T μ) : ∃ t : ℝ, y = t • x := by
  obtain ⟨t,e⟩ := exists_smul_eq_of_finrank_eq_one h.line
    (x := (⟨x,h.top⟩ : hSpace T μ)) (fun e => h.nonzero (congrArg Subtype.val e)) ⟨y,a⟩
  exact ⟨t,(congrArg Subtype.val e).symm⟩

theorem sign (a : A ∈ operators (Mstar M D)) : A x = x ∨ A x = -x := by
  have n := (mem_Mstar.mp a).1
  have u := n.horizontal h.top
  rw [show n.twist μ = μ from FaceOrbit.fixes h.toGenerated a] at u
  obtain ⟨t,e⟩ := h.scalar u
  have b := orthogonal_norm (mem_K.mp n.orthogonal).2 x
  rw [e,norm_smul,Real.norm_eq_abs,h.unit,mul_one] at b
  rcases le_total 0 t with p|p
  · rw [abs_of_nonneg p] at b
    exact .inl (by rw [e,b,one_smul])
  · rw [abs_of_nonpos p,neg_eq_iff_eq_neg] at b
    exact .inr (by rw [e,b,neg_one_smul])

theorem based (m : Member M D α A) (a : A x = x) : Based M D μ α A := by
  refine ⟨m,fun y b => ?_⟩
  obtain ⟨t,rfl⟩ := h.scalar b
  rw [map_smul,a]

end Summit

namespace Data
variable (d : Data M D α U)

include d in
theorem chamber (a : A ∈ operators (Mstar M D)) : Member M D α A := ⟨a,d.fixes a⟩

theorem cross (a : A ∈ operators (Mstar M D)) (u : U) (x : V) :
    A (d.lower u x) = d.lower (d.change A u) (A x) := by
  rw [d.lower_change a,rot_apply (mem_Mstar.mp a).1.orthogonal]

theorem faithful (g : Generated M D μ) (a : Based M D μ α A) (b : Based M D μ α B)
    (e : d.change A = d.change B) : A = B := by
  apply ContinuousLinearMap.ext
  intro v
  have t : v ∈ Submodule.span ℝ (vectors M μ (nodes M D)) := by rw [g.words]; trivial
  induction t using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨β,w⟩ := hy
    induction w with
    | start r => rw [a.top _ r,b.top _ r]
    | @lower ν x γ X s c p ih =>
      have f : γ ∈ positive M D := c.1
      rw [d.single,Set.mem_singleton_iff] at f
      rw [f,← d.range] at p
      obtain ⟨u,rfl⟩ := p
      rw [d.cross a.chamber,d.cross b.chamber,e,ih]
  | zero => simp
  | add _ _ _ _ h g => rw [map_add,map_add,h,g]
  | smul _ _ _ h => rw [map_smul,map_smul,h]

end Data

end QINilpotent.PaperII.RankOne
