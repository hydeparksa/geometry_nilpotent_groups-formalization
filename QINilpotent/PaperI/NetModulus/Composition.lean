module

public import QINilpotent.PaperI.NetModulus.Control

/-! When composing two moduli the powers of the input radius multiply. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {Ω E F U : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup U]
    {f : Ω → E → F} {g : Ω → E → U} {h : Ω → F → U}

theorem scale_tol {R : ℝ} (hR : 1 ≤ R) {j k : ℕ} (hj : j ≤ k) :
    (R^k)⁻¹ ≤ (R^j)⁻¹ := by
  have hr := zero_lt_one.trans_le hR
  rw [← one_div,← one_div]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hR hj)

theorem Controlled.comp (q : Controlled h) (p : Controlled f) :
    Controlled (fun ω x => h ω (f ω x)) := by
  obtain ⟨k,hk,a⟩ := p.size
  obtain ⟨m,hm,b⟩ := q.size
  have t : Tendsto (fun R : ℝ => R^k) atTop atTop := tendsto_pow_atTop hk.ne'
  refine ⟨⟨k*m,by positivity,?_⟩,fun j => ?_⟩
  · filter_upwards [a,t.eventually b] with R ha hb ω x hx
    rw [pow_mul]
    exact hb ω _ (ha ω x hx)
  · obtain ⟨u,hu⟩ := q.change j
    obtain ⟨d,hd⟩ := p.change (k*u)
    refine ⟨d,?_⟩
    filter_upwards [a,t.eventually hu,hd,eventually_ge_atTop (1:ℝ)] with R ha hb hc hR ω x y hx hy he
    have hh := hc ω x y hx hy he
    rw [pow_mul] at hh
    refine (hb ω _ _ (ha ω x hx) (ha ω y hy) hh).trans ?_
    rw [← pow_mul]
    exact scale_tol hR (Nat.le_mul_of_pos_left j hk)

theorem Controlled.id : Controlled (fun _ : Ω => fun x : E => x) :=
  ⟨⟨1,by decide,Eventually.of_forall fun _ _ _ hx => by rwa [pow_one]⟩,
    fun k => ⟨k,Eventually.of_forall fun _ _ _ _ _ _ h => h⟩⟩

theorem Controlled.const {v : Ω → F} {B : ℝ} (hv : ∀ ω, ‖v ω‖ ≤ B) :
    Controlled (fun ω (_ : E) => v ω) := by
  refine ⟨⟨1,by decide,?_⟩,fun k => ⟨1,?_⟩⟩
  · filter_upwards [eventually_ge_atTop B] with R hR ω _ _
    rw [pow_one]
    exact (hv ω).trans hR
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR ω _ _ _ _ _
    rw [dist_self]
    positivity

end QINilpotent.PaperI.Geometry
