module

public import QINilpotent.PaperII.SymplecticFace.Six

/-! Actions at the first two weights. -/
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

theorem Pup0 : (P†) x = 0 :=
  Wall.raise_zero d.frame.toChamber d.frame.highest d.path.left.1.1 d.one.1 d.frame.top

theorem turn0 : (P†) (P x) = x ∧ P (P x) = 0 :=
  ShortString.next d.frame.toChamber d.path.left d.one d.frame.top d.Pup0
    (by norm_num [d.mark.value,d.aa,d.ab,d.ac])

theorem Qup0 : (Q†) x = 0 :=
  Wall.raise_zero d.frame.toChamber d.frame.highest d.path.middle.1.1 d.two.1 d.frame.top

theorem Qdown0 : Q x = 0 :=
  stop d.frame.toChamber d.path.middle d.two d.frame.top d.Qup0
    (by norm_num [d.mb,d.ba,d.bb,d.bc])

theorem Rup0 : (R†) x = 0 :=
  Wall.raise_zero d.frame.toChamber d.frame.highest d.path.right.1.1 d.three.1 d.frame.top

theorem Rdown0 : R x = 0 :=
  stop d.frame.toChamber d.path.right d.three d.frame.top d.Rup0
    (by norm_num [d.mc,d.ca,d.cb,d.cc])

theorem Qup1 : (Q†) (P x) = 0 := by
  rw [ShortString.cross d.frame.toChamber d.path.middle d.two d.path.left d.one (d.path.first_ne).symm,d.Qup0,map_zero]

theorem turn1 : (Q†) (Q (P x)) = P x ∧ Q (Q (P x)) = 0 :=
  ShortString.next d.frame.toChamber d.path.middle d.two d.w₁ d.Qup1
    (by norm_num [d.mb,d.ba,d.bb,d.bc])

theorem Rup1 : (R†) (P x) = 0 := by
  rw [ShortString.cross d.frame.toChamber d.path.right d.three d.path.left d.one (d.path.ends_ne).symm,d.Rup0,map_zero]

theorem Rdown1 : R (P x) = 0 :=
  stop d.frame.toChamber d.path.right d.three d.w₁ d.Rup1
    (by norm_num [d.mc,d.ca,d.cb,d.cc])

end Six

end QINilpotent.PaperII.Higher
