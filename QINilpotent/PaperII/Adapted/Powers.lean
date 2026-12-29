module

public import QINilpotent.PaperII.Adapted.Fixed

/-! Restore scalar factors and pass to the identity component. The
positive powers are written as the flow of a self-adjoint logarithm. -/
@[expose] public section
namespace QINilpotent.PaperII.Adapted
open Module Filter Topology Set Metric
open scoped RealInnerProductSpace InnerProduct

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a : V ≃ₗ[ℝ] V} {ρ : Action V W} {p : W}

open Variation

def PolarGroup (G : Subgroup (V ≃ₗ[ℝ] V)) : Prop :=
  ∀ a ∈ G, ∃ X : V →L[ℝ] V, X† = X ∧ flow X 1 = (operator a)† * operator a ∧
    ∀ t : ℝ, flow X t ∈ operators G

theorem flow_equiv (A : V →L[ℝ] V) (t : ℝ) :
    ∃ a : V ≃ₗ[ℝ] V, operator a = flow A t := by
  refine ⟨LinearEquiv.ofLinearMap (flow A t).toLinearMap (flow A (-t)).toLinearMap ?_ ?_,rfl⟩
  · exact LinearMap.ext (flow_inverse A t)
  · exact LinearMap.ext (fun x => by
      change flow A (-t) (flow A t x) = x
      simpa only [neg_neg] using flow_inverse A (-t) x)

theorem flow_shift (A : V →L[ℝ] V) (r t : ℝ) :
    flow (A + r • 1) t = Real.exp (t*r) • flow A t := by
  let := NormedAlgebra.restrictScalars ℚ ℝ (V →L[ℝ] V)
  have comm : Commute (t • A) (t • (r • (1 : V →L[ℝ] V))) :=
    (((Commute.one_right A).smul_right r).smul_left t).smul_right t
  have eq : flow (r • (1 : V →L[ℝ] V)) t = Real.exp (t*r) • (1 : V →L[ℝ] V) :=
    ContinuousLinearMap.ext fun x => flow_eigen (r := r) (x := x) (A := r • 1) rfl t
  rw [flow,smul_add,NormedSpace.exp_add_of_commute comm]
  change flow A t * flow _ t = _
  rw [eq,mul_smul_comm,mul_one]

theorem operators_mul {A B : V →L[ℝ] V} (ha : A ∈ operators G) (hb : B ∈ operators G) :
    A * B ∈ operators G := by
  obtain ⟨a,ha,rfl⟩ := ha
  obtain ⟨b,hb,rfl⟩ := hb
  exact ⟨a*b,G.mul_mem ha hb,rfl⟩

theorem LineGroup.polar (hl : LineGroup G ρ p) (hs : Scalars G)
    (hm : ρ.Minimal p) : PolarGroup G := by
  intro a ha
  obtain ⟨t,ht,b,hb,eq,ub⟩ := hs.normalise ha
  obtain ⟨X,hx,h⟩ := polar_log ub.ne
  let r := Real.log ((t*t)⁻¹)
  have er : Real.exp r = (t*t)⁻¹ := Real.exp_log (by positivity)
  refine ⟨X + r • 1,?_,?_,fun s => ?_⟩
  · rw [map_add,adj_smul,hx,show (1 : V →L[ℝ] V)† = 1 from star_one _]
  · rw [flow_shift,one_mul,er,h,eq,adj_smul,smul_mul_assoc,mul_smul_comm,smul_smul t t,
      inv_smul_smul₀ (by positivity : t*t ≠ 0)]
  · obtain ⟨d,hd⟩ := flow_equiv X s
    have mem : d ∈ G := by
      apply (hl d).mpr
      exact ⟨1,by rw [hd,hm.fixes hx h ub ((hl b).mp hb) s,one_smul]⟩
    obtain ⟨c,hc,ce⟩ := hs _ (Real.exp_pos (s*r))
    refine ⟨c*d,G.mul_mem hc mem,?_⟩
    rw [op_mul,ce,hd,smul_mul_assoc,one_mul,flow_shift]

theorem flow_connected {X : V →L[ℝ] V} (h : ∀ t, flow X t ∈ operators G) (s : ℝ) :
    flow X s ∈ connectedComponentIn (operators G) 1 :=
  (isPreconnected_range (flow_cont X)).subset_connectedComponentIn
    ⟨0,flow_zero X⟩ (by rintro _ ⟨t,rfl⟩; exact h t) (mem_range_self s)

theorem PolarGroup.transpose (h : PolarGroup G) (ha : a ∈ G) :
    (operator a)† ∈ operators G := by
  obtain ⟨X,_,eq,f⟩ := h a ha
  have m := operators_mul (f 1) (show operator a⁻¹ ∈ operators G from ⟨_,G.inv_mem ha,rfl⟩)
  rwa [eq,mul_assoc,op_inv,mul_one] at m

theorem PolarGroup.powers (h : PolarGroup G) (ha : a ∈ G) :
    ∃ X : V →L[ℝ] V, X† = X ∧ flow X 1 = (operator a)† * operator a ∧
      ∀ t : ℝ, flow X t ∈ connectedComponentIn (operators G) 1 := by
  obtain ⟨X,hx,eq,f⟩ := h a ha
  exact ⟨X,hx,eq,flow_connected f⟩

end QINilpotent.PaperII.Adapted
