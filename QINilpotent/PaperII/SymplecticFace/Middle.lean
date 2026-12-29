module

public import QINilpotent.PaperII.SymplecticFace.First

/-! Actions at the two weights joined by the long root. -/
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

theorem Pup2 : (P†) (Q (P x)) = 0 := by
  rw [ShortString.cross d.frame.toChamber d.path.left d.one d.path.middle d.two d.path.first_ne,d.turn0.1,d.Qdown0]

theorem Pdown2 : P (Q (P x)) = 0 :=
  stop d.frame.toChamber d.path.left d.one d.w₂ d.Pup2
    (by norm_num [d.mark.value,d.aa,d.ab,d.ac])

theorem Rup2 : (R†) (Q (P x)) = 0 := by
  rw [ShortString.cross d.frame.toChamber d.path.right d.three d.path.middle d.two (d.path.last_ne (by decide)).symm,d.Rup1,map_zero]

theorem turn2 : (R†) (R (Q (P x))) = Q (P x) ∧ R (R (Q (P x))) = 0 :=
  ShortString.next d.frame.toChamber d.path.right d.three d.w₂ d.Rup2
    (by norm_num [d.mc,d.ca,d.cb,d.cc])

theorem Pup3 : (P†) (R (Q (P x))) = 0 := by
  rw [ShortString.cross d.frame.toChamber d.path.left d.one d.path.right d.three d.path.ends_ne,d.Pup2,map_zero]

theorem Pdown3 : P (R (Q (P x))) = 0 :=
  stop d.frame.toChamber d.path.left d.one d.w₃ d.Pup3
    (by norm_num [d.mark.value,d.aa,d.ab,d.ac])

theorem Qup3 : (Q†) (R (Q (P x))) = 0 := by
  rw [ShortString.cross d.frame.toChamber d.path.middle d.two d.path.right d.three (d.path.last_ne (by decide)),d.turn1.1,d.Rdown1]

theorem turn3 : (Q†) (Q (R (Q (P x)))) = R (Q (P x)) ∧ Q (Q (R (Q (P x)))) = 0 :=
  ShortString.next d.frame.toChamber d.path.middle d.two d.w₃ d.Qup3
    (by norm_num [d.mb,d.ba,d.bb,d.bc])

end Six

end QINilpotent.PaperII.Higher
