module

public import QINilpotent.PaperII.Shared.HorizontalBounds

/-! Paper II §2, red:shift, through the conclusion u = 0. Start with
the contact equations on almost every parallel line. The geometric
bounds and the induction for deeper layers are separate obligations. -/
@[expose] public section
namespace QINilpotent.PaperII
open MeasureTheory Measure Filter NNReal

variable {G L V Z : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {e : ExpChart G L} {D : Dilations G} {P : Horizontal e D V}
    {E : Submodule ℝ V} {R : Triple V Z}
    {u : G → V} {w : G → V →ₗ[ℝ] Z} {z : G → Z}
    {K J M : ℝ≥0} {B : G ≃ G} {b : G} {j : ℕ}

variable [IsTopologicalGroup G]

theorem constant_of_generation (gen : P.H ⊤ = ⊤) {f : G → Z} (hf : Continuous f)
    (h : ∀ v, alongDeriv P f v (fun _ => 0)) (x : G) : f x = f 1 := by
  have inv : P.H ⊤ ≤ periods f := by
    refine (Subgroup.closure _).topologicalClosure_minimal ((Subgroup.closure_le _).mpr ?_)
      (periods_closed hf)
    rintro _ ⟨v,t,rfl⟩ g
    have d := h v g
    have eq := is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt)
      (fun s => (d s).deriv) t 0
    simpa [Horizontal.lines,Horizontal.lift,e.zero] using eq
  have mem : x ∈ P.H ⊤ := by rw [gen]; exact Subgroup.mem_top _
  simpa using inv mem 1

variable [MeasurableSpace G] {μ : Measure G}

structure ContactLines (μ : Measure G) (P : Horizontal e D V)
    (R : Triple V Z) (u : G → V) (w : G → V →ₗ[ℝ] Z) (z : G → Z) : Prop where
  continuous : ∀ a, Continuous (fun x => w x a)
  ac : ∀ a v, ∀ᵐ x ∂μ, ∀ t, AbsolutelyContinuousOnInterval (fun s => w (path P x v s) a) 0 t
  continuous_z : Continuous z
  ac_z : ∀ v, ∀ᵐ x ∂μ, ∀ t, AbsolutelyContinuousOnInterval (z ∘ path P x v) 0 t
  equations : ∀ v, ∀ᵐ x ∂μ, ∀ᵐ t : ℝ, contactAt R u w z (path P x v) v t

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ Z] [IsOpenPosMeasure μ]

theorem ContactLines.second (h : ContactLines μ P R u w z) (cu : Continuous u)
    {a : V} (ha : ∀ x y, R.T a (u x) (u y) = 0) (v : V) :
    alongDeriv P (fun x => w x a) v (fun x => -R.T a v (u x)) := by
  apply aeAlongDeriv.upgrade (μ := μ) _ (h.continuous a)
    (((R.T a v).continuous_of_finiteDimensional.comp cu).neg)
  exact ((h.ac a v).and (h.equations v)).mono fun _ hx =>
    ⟨hx.1, hx.2.mono fun _ ht => ht.second ha⟩

theorem ContactLines.constant (h : ContactLines μ P R u w z) (cu : Continuous u)
    (gen : P.H ⊤ = ⊤) (hu : ∀ x, u x ∈ E)
    (hm : ∀ a ∈ E, ∀ v x, R.T a v (u x) = 0) (a : V) (ha : a ∈ E) (x : G) :
    w x a = w 1 a := by
  apply constant_of_generation gen (h.continuous a) _ x
  intro v
  simpa only [hm a ha, neg_zero] using h.second cu (mixed_zero hu hm a) v

variable [IsIsometricSMul G G] [LocallyCompactSpace G] (T : Triangular e)

omit [IsIsometricSMul G G] [LocallyCompactSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [FiniteDimensional ℝ Z] in
theorem corrected_continuous (cu : Continuous u) (cz : Continuous z) :
    Continuous (corrected P u w z) :=
  (cz.add (((w 1).continuous_of_finiteDimensional.comp cu).const_smul (1/2 : ℝ))).add
    ((w 1).continuous_of_finiteDimensional.comp P.cont)

theorem ContactLines.third (h : ContactLines μ P R u w z) (lu : LipschitzWith M u)
    (hu : ∀ y, u y ∈ E) (hm : ∀ a ∈ E, ∀ v y, R.T a v (u y) = 0)
    (he : ∀ a ∈ E, ∀ y, w y a = w 1 a) (v : V) :
    alongDeriv P (corrected P u w z) v (fun x => -centred w v x) := by
  apply aeAlongDeriv.upgrade (μ := μ) _ (corrected_continuous lu.continuous h.continuous_z)
    (((h.continuous v).sub continuous_const).neg)
  apply ((h.ac_z v).and (h.equations v)).mono
  intro x hx
  refine ⟨fun t => ?_, hx.2.mono fun _ ht => ht.third hu hm he⟩
  obtain ⟨_,lp⟩ := P.proj_lip
  have line := (isometry_mul_left x).lipschitzWith.comp ((P.lines ⊤).lip ⟨v,Submodule.mem_top⟩)
  have l := (w 1).toContinuousLinearMap.lipschitzWith
  have au := (l.comp (lu.comp line)).lipschitzOnWith.absolutelyContinuousOnInterval
    (a := 0) (b := t)
  have ap := (l.comp (lp.comp line)).lipschitzOnWith.absolutelyContinuousOnInterval
    (a := 0) (b := t)
  exact ((hx.1 t).add (au.const_smul (1/2 : ℝ))).add ap

omit [MeasurableSpace G] [FiniteDimensional ℝ V] [IsIsometricSMul G G] [LocallyCompactSpace G] in
theorem displacement_continuous (P : Horizontal e D V) (b : G)
    (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm) : Continuous (displacement P B b) :=
  (P.cont.comp (hf.continuous.comp (continuous_const.mul hi.continuous))).sub P.cont

include T in
theorem vanish_from_contact (hr : respects B (P.I E)) (hb : b ∈ P.I E)
    (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm) (hj : 2 ≤ j) (hs : powerScale D j b)
    (hc : R.common = ⊥) (gen : generates P)
    (h : ContactLines μ P R (displacement P B b) w z)
    (bound : ∀ a, ∃ C : ℝ, ∀ x, ‖w x a‖ ≤ C)
    (hm : ∀ a ∈ E, ∀ v x, R.T a v (displacement P B b x) = 0) (x : G) :
    displacement P B b x = 0 := by
  have cu := displacement_continuous P b hf hi
  have hu := displacement_mem hr hb
  have he := h.constant cu gen.top hu hm
  obtain ⟨_,lp⟩ := P.proj_lip
  have lu := (lp.comp (hf.comp ((isometry_mul_left b).lipschitzWith.comp hi))).sub lp
  have dz := h.third lu hu hm he
  obtain ⟨_,hz⟩ := horizontal_bound gen (corrected_continuous (P := P) (w := w) cu h.continuous_z)
    (fun a => by
      obtain ⟨C,hC⟩ := bound a
      refine ⟨_,dz a,C+C,fun x => ?_⟩
      rw [norm_neg]
      exact (norm_sub_le _ _).trans (add_le_add (hC x) (hC 1)))
  refine displacement_zero T R hr hb hf hj hs hc hz (centred w)
    (fun a ha y => sub_eq_zero.mpr (he a ha y)) dz ?_ x
  intro a v y t
  exact (h.second cu (mixed_zero hu hm a) v y t).sub_const (w 1 a)

include T in
/-- Both branches in red:shift. The higher-layer induction supplies
comm and the second-coordinate bound. -/
theorem horizontal_shift (hr : respects B (P.I E)) (hb : b ∈ P.I E)
    (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm) (hj : 2 ≤ j) (hs : powerScale D j b)
    (hc : R.common = ⊥) (gen : generates P)
    (h : ContactLines μ P R (displacement P B b) w z)
    (bound : ∀ a, ∃ C : ℝ, ∀ x, ‖w x a‖ ≤ C)
    (comm : ∀ y, P.p (B (b*y)) = P.p (B (y*b)))
    (branch :
      (∀ a ∈ E, ∀ v ∈ E, ∀ y ∈ E, R.T a v y = 0) ∨
      ((∀ a ∈ E, ∀ v, ∀ y ∈ R.restricted E, R.T a v y = 0) ∧
        ∀ x v, v ∈ E → ∃ d : V ⧸ R.restricted E, ∀ t : ℝ,
          (R.restricted E).mkQL (P.p (shift B b (path P x v t))) =
            (R.restricted E).mkQL (P.p (shift B b x)) + t • d))
    (y : G) : P.p (B (b*y)) = P.p (B y) := by
  have cu := displacement_continuous P b hf hi
  have hu := displacement_mem hr hb
  suffices ∀ a ∈ E, ∀ v x, R.T a v (displacement P B b x) = 0 by
    have eq := vanish_from_contact T hr hb hf hi hj hs hc gen h bound this (B y)
    simpa [displacement,shift,sub_eq_zero] using eq
  rcases branch with triv | ⟨rest,aff⟩
  · have der (a : V) (ha : a ∈ E) := h.second cu (fun x y => triv a ha _ (hu x) _ (hu y))
    apply first_case T R hr hb hf hj hs triv (fun a g => w g a) _ der
    intro a ha
    apply horizontal_bound gen (h.continuous a)
    intro v
    obtain ⟨C,hC⟩ := projected_bound hf comm (R.T a v).toContinuousLinearMap
    refine ⟨_,der a ha v,C,fun x => ?_⟩
    rw [norm_neg]
    exact hC x
  · exact fun a ha v x => rest a ha v _ (second_case T R hr hb hf hi hj hs comm aff x)

/-- Once the horizontal displacement is zero, the next two coordinates
are those of one fixed left translation in the three-step quotient. -/
theorem ContactLines.fixed_translation (h : ContactLines μ P R u w z)
    (gen : generates P) (hu : ∀ x, u x = 0) :
    (∀ x, w x = w 1) ∧ (∀ x, z x = z 1 - w 1 (P.p x)) := by
  have cu : Continuous u := by rw [show u = fun _ => 0 from funext hu]; exact continuous_const
  have hw (a : V) (x : G) : w x a = w 1 a := by
    apply constant_of_generation gen.top (h.continuous a) _ x
    intro v
    simpa only [hu,map_zero,neg_zero] using
      h.second cu (a := a) (fun _ _ => by rw [hu, map_zero]; rfl) v
  refine ⟨fun x => LinearMap.ext (fun a => hw a x), fun x => ?_⟩
  let F (g : G) := z g + w 1 (P.p g)
  have cf : Continuous F :=
    h.continuous_z.add ((w 1).continuous_of_finiteDimensional.comp P.cont)
  have lu : LipschitzWith 0 u := by
    rw [show u = fun _ => 0 from funext hu]
    exact LipschitzWith.const _
  have eq : corrected P u w z = F := by
    ext g
    simp [corrected,F,hu]
  have dz (v : V) : alongDeriv P F v (fun _ => 0) := by
    have d := h.third lu (E := ⊤) (fun _ => Submodule.mem_top)
      (fun _ _ _ _ => by rw [hu,map_zero]) (fun a _ => hw a) v
    simpa only [eq,centred,hw,sub_self,neg_zero] using d
  rw [eq_sub_iff_add_eq]
  simpa only [F,P.one,map_zero,add_zero] using constant_of_generation gen.top cf dz x

end QINilpotent.PaperII
