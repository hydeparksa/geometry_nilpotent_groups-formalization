module

public import QINilpotent.PaperII.Shared.Iteration
public import QINilpotent.Common.Triple

/-! Paper II §2, red:shift. We use the second coordinate through its
brackets with horizontal vectors. This avoids choosing coordinates on
the quotient of the second layer by its central part. -/
@[expose] public section
namespace QINilpotent.PaperII
open Filter NNReal

variable {G L V Z : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {e : ExpChart G L} {D : Dilations G} {P : Horizontal e D V}
    {E : Submodule ℝ V} {K J : ℝ≥0} {B : G ≃ G} {b : G} {j : ℕ}

/-- The horizontal derivative in direction v has continuous-line formula d.
Its value is specified at every point of each parallel line. -/
def alongDeriv (P : Horizontal e D V) (f : G → Z) (v : V) (d : G → Z) : Prop :=
  ∀ x t, HasDerivAt (fun s : ℝ => f (x * P.lift (s • v))) (d (x * P.lift (t • v))) t

theorem alongDeriv.periods {N : Subgroup G} [N.Normal]
    {f d : G → Z} {v : V} (hd : alongDeriv P f v d)
    (h : N ≤ periods f) : N ≤ periods d := by
  intro a ha x
  have eq (s : ℝ) : f (x * a * P.lift (s • v)) = f (x * P.lift (s • v)) := by
    let y := P.lift (s • v)
    have mem : y⁻¹ * a * y ∈ N := by
      simpa using Subgroup.Normal.conj_mem a ha y⁻¹
    simpa [mul_assoc, y] using h mem (x*y)
  have he := (hd (x*a) 0).unique ((hd x 0).congr_of_eventuallyEq (Eventually.of_forall eq))
  simpa [Horizontal.lift,e.zero] using he

variable [IsIsometricSMul G G] [IsTopologicalGroup G] (T : Triangular e)

include T in
theorem zero_on_lines {f : G → Z} (hf : LipschitzWith K f)
    (h : ∀ v ∈ E, alongDeriv P f v (fun _ => 0)) : P.I E ≤ periods f := by
  apply scalar_normal T hf
  intro v hv t g
  have hd := h v hv g
  have eq := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simpa [Horizontal.lift,e.zero] using eq

variable [LocallyCompactSpace G] (R : Triple V Z)

omit [IsIsometricSMul G G] [LocallyCompactSpace G] in
theorem displacement_mem [FiniteDimensional ℝ V] (hr : respects B (P.I E))
    (hb : b ∈ P.I E) (x : G) : displacement P B b x ∈ E := by
  have : (P.I E).Normal := (Subgroup.normalClosure _).is_normal_topologicalClosure
  have hp := P.project_I E (shift_respects hr hb x)
  rwa [P.add,P.inv,add_comm,← sub_eq_add_neg] at hp

include T in
/-- First case of red:shift. For e ∈ E, f e stands for [e,v]. Because
T(E,E,E) vanishes, the derivative of this bracket has no quadratic term. -/
theorem first_case [FiniteDimensional ℝ V] (hr : respects B (P.I E)) (hb : b ∈ P.I E)
    (hf : LipschitzWith K B) (hj : 2 ≤ j) (hs : powerScale D j b)
    (hE : ∀ a ∈ E, ∀ v ∈ E, ∀ w ∈ E, R.T a v w = 0)
    (f : V → G → Z) (lip : ∀ a ∈ E, ∃ C, LipschitzWith C (f a))
    (diff : ∀ a ∈ E, ∀ v, alongDeriv P (f a) v (fun x => -R.T a v (displacement P B b x))) :
    ∀ a ∈ E, ∀ v x, R.T a v (displacement P B b x) = 0 := by
  have : (P.I E).Normal := (Subgroup.normalClosure _).is_normal_topologicalClosure
  intro a ha v x
  obtain ⟨_,hl⟩ := lip a ha
  have inv : P.I E ≤ periods (f a) := by
    apply zero_on_lines T hl
    intro w hw
    have d := diff a ha w
    have eq : (fun y => -R.T a w (displacement P B b y)) = fun _ => 0 :=
      funext fun y => by rw [hE a ha w hw _ (displacement_mem hr hb y), neg_zero]
    rwa [eq] at d
  have h := (diff a ha v).periods inv
  exact projection_zero P hr hb hf hj hs (R.T a v).toContinuousLinearMap
    (fun _ hm y => neg_injective (h hm y)) x

include T in
/-- Final iteration in red:shift. Here z is the corrected third coordinate
and w a is [a,v-b₀]. Two differentiations recover every T(a,v,u). -/
theorem displacement_zero (hr : respects B (P.I E)) (hb : b ∈ P.I E)
    (hf : LipschitzWith K B) (hj : 2 ≤ j) (hs : powerScale D j b)
    (hc : R.common = ⊥) {z : G → Z} (hz : LipschitzWith J z) (w : V → G → Z)
    (onE : ∀ a ∈ E, ∀ x, w a x = 0)
    (dz : ∀ a, alongDeriv P z a (fun x => -w a x))
    (dw : ∀ a v, alongDeriv P (w a) v (fun x => -R.T a v (displacement P B b x))) (x : G) :
    displacement P B b x = 0 := by
  have : (P.I E).Normal := (Subgroup.normalClosure _).is_normal_topologicalClosure
  have inv : P.I E ≤ periods z := by
    apply zero_on_lines T hz
    intro a ha
    simpa only [onE a ha, neg_zero] using dz a
  have iw (a : V) : P.I E ≤ periods (w a) :=
    fun _ hm y => neg_injective ((dz a).periods inv hm y)
  apply projection_zero P hr hb hf hj hs (ContinuousLinearMap.id ℝ V) _ x
  intro g hg y
  have mem : displacement P B b (y*g) - displacement P B b y ∈ R.common := by
    apply R.mem_common.mpr
    intro a v
    rw [map_sub,sub_eq_zero]
    exact neg_injective ((dw a v).periods (iw a) hg y)
  rw [hc, Submodule.mem_bot, sub_eq_zero] at mem
  exact mem

end QINilpotent.PaperII
