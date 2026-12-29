module

public import QINilpotent.PaperI.TransportMetric.Joint
public import QINilpotent.PaperI.TransportMetric.Operator

/-! The spectral theorem in the passive metric, for a single operator and for a commuting family. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Detection Scaling Measure Geometry
open Estimates Transfer Areas Powers Traces

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
variable {E : Type*} [AddCommGroup E] [Module ℝ E] (P : Representatives T E)
    {d : U} (h : Definite T d)
variable [FiniteDimensional ℝ E]

namespace Representatives

theorem single_basis {s : U} (hs : s ∈ T.first) :
    ∃ (n : ℕ) (b : Basis (Fin n) ℝ E) (r : Fin n → ℝ),
      ∀ j, P.row h s (b j) = r j • b j := by
  let c := P.core h
  let _ : NormedAddCommGroup E := c.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ E := InnerProductSpace.ofCore c.toCore
  have sym : (P.row h s).IsSymmetric := P.row_symm h hs
  obtain ⟨n,b,_,e⟩ := joint_basis (A := fun _ : Unit => P.row h s)
    (fun _ => sym) (fun _ _ => Commute.refl _)
  choose r hr using e ()
  exact ⟨n,b,r,hr⟩

def Commutes (h : Definite T d) :=
  ∀ s ∈ T.first, ∀ r ∈ radical T, Commute (P.row h s) (P.row h r)

theorem diagonal_basis (hc : P.Commutes h) :
    ∃ (n : ℕ) (b : Basis (Fin n) ℝ E),
      (∀ j k, P.form d (b j) (b k) = if j = k then 1 else 0) ∧
      ∀ s ∈ T.first, ∀ j, P.row h s (b j) = P.form s (b j) (b j) • b j := by
  let c := P.core h
  let _ : NormedAddCommGroup E := c.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ E := InnerProductSpace.ofCore c.toCore
  have sym (s : T.first) : (P.row h s).IsSymmetric := P.row_symm h s.property
  obtain ⟨n,b,o,e⟩ := joint_basis (A := fun s : T.first => P.row h s) sym
    (fun s t => hc _ s.property _ (first_le_radical T t.property))
  have unit : ∀ j k, P.form d (b j) (b k) = if j = k then 1 else 0 :=
    orthonormal_iff_ite.mp o
  refine ⟨n,b,unit,fun s hs j => ?_⟩
  obtain ⟨r,hr⟩ := e ⟨s,hs⟩ j
  change P.row h s (b j) = r • b j at hr
  rw [← P.row_apply h,hr,map_smul,LinearMap.smul_apply,unit,ite_eq_left rfl,smul_eq_mul,mul_one]

end Representatives

end QINilpotent.PaperI.Transport
