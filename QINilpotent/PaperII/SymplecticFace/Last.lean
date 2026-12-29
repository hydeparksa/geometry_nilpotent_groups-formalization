module

public import QINilpotent.PaperII.SymplecticFace.Middle

/-! Actions at the last two weights. -/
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
    {z : V} {P Q R : V →L[ℝ] V}
namespace Six
variable (d : Six M D μ α β γ x P Q R)
include d

open ShortString

theorem Pup4 : (P†) (Q (R (Q (P x)))) = 0 := by
  rw [ShortString.cross d.frame.toChamber d.path.left d.one d.path.middle d.two d.path.first_ne,d.Pup3,map_zero]

theorem turn4 : (P†) (P (Q (R (Q (P x))))) = Q (R (Q (P x))) ∧ P (P (Q (R (Q (P x))))) = 0 :=
  ShortString.next d.frame.toChamber d.path.left d.one d.w₄ d.Pup4
    (by norm_num [d.mark.value,d.aa,d.ab,d.ac])

theorem Rup4 : (R†) (Q (R (Q (P x)))) = 0 := by
  rw [ShortString.cross d.frame.toChamber d.path.right d.three d.path.middle d.two (d.path.last_ne (by decide)).symm,d.turn2.1,d.turn1.2]

theorem Rdown4 : R (Q (R (Q (P x)))) = 0 :=
  stop d.frame.toChamber d.path.right d.three d.w₄ d.Rup4
    (by norm_num [d.mc,d.ca,d.cb,d.cc])

theorem Qup5 : (Q†) (P (Q (R (Q (P x))))) = 0 := by
  rw [ShortString.cross d.frame.toChamber d.path.middle d.two d.path.left d.one (d.path.first_ne).symm,d.turn3.1,d.Pdown3]

theorem Qdown5 : Q (P (Q (R (Q (P x))))) = 0 :=
  stop d.frame.toChamber d.path.middle d.two d.w₅ d.Qup5
    (by norm_num [d.mb,d.ba,d.bb,d.bc])

theorem Rup5 : (R†) (P (Q (R (Q (P x))))) = 0 := by
  rw [ShortString.cross d.frame.toChamber d.path.right d.three d.path.left d.one (d.path.ends_ne).symm,d.Rup4,map_zero]

theorem Rdown5 : R (P (Q (R (Q (P x))))) = 0 :=
  stop d.frame.toChamber d.path.right d.three d.w₅ d.Rup5
    (by norm_num [d.mc,d.ca,d.cb,d.cc])

end Six

end QINilpotent.PaperII.Higher
