module

public import QINilpotent.PaperI.TransportMetric.Basis

/-! Lifting simultaneous orthonormal coordinates through the radical. Off-block entries vanish for every radical reading. -/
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

theorem frame (hc : P.Commutes h) :
    ∃ (n : ℕ) (F : Frame T (Fin n)), F.d = d := by
  obtain ⟨n,b,u,e⟩ := P.diagonal_basis h hc
  let x := fun i => (b.coord i).comp P.p
  let f := fun i => P.s (b i)
  have ev (i j : Fin n) : x i (f j) = if i = j then 1 else 0 := by
    simp [x,f,P.inv,Basis.coord_apply,Basis.repr_self,Finsupp.single_apply]
  refine ⟨n,⟨f,x,ev,?_,?_,d,h.1,u,?_,?_⟩,rfl⟩
  · intro j v hv
    rw [show x j = (b.coord j).comp P.p from rfl,LinearMap.comp_apply,(P.zero _).mpr hv,map_zero]
  · intro v
    rw [← P.zero,map_sub,_root_.map_sum]
    simp only [x,f,map_smul,P.inv,LinearMap.comp_apply,Basis.coord_apply,b.sum_repr,sub_self]
  · intro s hs j k ne
    change P.form s (b j) (b k) = 0
    rw [← P.row_apply h,e _ hs,map_smul,LinearMap.smul_apply,u,ite_eq_right ne,smul_zero]
  · intro s hs r hr j k
    change (P.form s (b j) (b j) - P.form s (b k) (b k)) * P.form r (b j) (b k) = 0
    have eq := LinearMap.congr_fun (hc _ hs _ hr).eq (b j)
    rw [mul_apply_eq_comp,mul_apply_eq_comp,e s hs] at eq
    have a := congrArg (fun z => P.form d z (b k)) eq
    rw [P.row_symm h hs,e s hs,map_smul,map_smul,map_smul,
      LinearMap.smul_apply,P.row_apply] at a
    rw [sub_mul,sub_eq_zero]
    exact a.symm

end Representatives

end QINilpotent.PaperI.Transport
