module

public import QINilpotent.PaperI.BoxPolynomial.Ray

/-! A based polynomial of subquadratic growth is a linear function of abelianisation. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII PaperII.Weak PaperII.FiniteType Filter Topology MeasureTheory Measure

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
variable {ρ B : ℝ} {g : G → ℝ}

theorem radial_rigidity [FiniteDimensional ℝ L] (hp : 0 < ρ)
    (bound : ∀ (j : ℕ) {y : G}, dist 1 y ≤ ρ*8^j → ‖g y‖ ≤ B*32^j)
    (base : g 1 = 0) {n : ℕ} {p : L → ℂ} (poly : Poly n p)
    (eq : ∀ x, g (e.exp x) = (p x).re) :
    ∃ a : V →ₗ[ℝ] ℝ, ∀ y, g y = a (H.horizontal.p y) := by
  obtain ⟨a,h⟩ := radial_polynomial H poly
  have zero : (p 0).re = 0 := by rw [← eq,e.zero,base]
  refine ⟨a,fun y => ?_⟩
  obtain ⟨x,rfl⟩ := e.exp.surjective y
  obtain ⟨K,hK⟩ := radial_growth D hp bound (e.exp x)
  obtain ⟨q,hq⟩ := h x
  have z : q = 0 := by
    refine radial_zero (a := a (H.first x)) (K := K) fun j => ?_
    have ht : 0 < (8:ℝ)^j := by positivity
    have est := hK j
    rwa [← D.linear_exp e ht,eq,hq ht,zero,zero_add] at est
  have u := hq zero_lt_one
  rw [dilation_one H,zero,zero_add,one_mul,z,Polynomial.eval_zero,mul_zero,add_zero] at u
  rw [eq,u,H.horizontal_exp]

end QINilpotent.PaperI.Geometry
