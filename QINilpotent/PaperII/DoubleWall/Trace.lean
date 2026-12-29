module

public import QINilpotent.PaperII.DoubleWall.Volume

/-! Paper II §12. The trace of the triple product. A fourth
unit forces the trace to vanish by anticommutation. On the other
hand each of the four line projections has trace one. -/
@[expose] public section
namespace QINilpotent.PaperII.DoubleWall
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace
open Edge

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}
    {P Q : Submodule ℝ (V →L[ℝ] V)}
variable {C W : V →L[ℝ] V}

noncomputable def spin (d : Pair G D α) (z : Z ∈ rootSpace G T (-(α+α))) :
    rootSpace G T (-α) →ₗ[ℝ] rootSpace G T (-α) :=
  (cliff Z).restrict fun _ v => d.short_mem z v

theorem spin_apply (d : Pair G D α) (z : Z ∈ rootSpace G T (-(α+α)))
    (Y : rootSpace G T (-α)) : (spin d z Y).val = cliff Z Y.val := rfl

noncomputable def projection (u : UnitLowering G α X) :
    rootSpace G T (-α) →ₗ[ℝ] rootSpace G T (-α) :=
  ((dot α X).domRestrict _).smulRight ⟨X,u.1⟩

theorem projection_trace (u : UnitLowering G α X) :
    LinearMap.trace ℝ _ (projection u) = 1 := by
  rw [projection,LinearMap.trace_smulRight]
  exact u.2

theorem trace_four {S : Type*} [AddCommGroup S] [Module ℝ S] [FiniteDimensional ℝ S]
    (a b c d : S →ₗ[ℝ] S) (ha : LinearMap.trace ℝ _ a = 1)
    (hb : LinearMap.trace ℝ _ b = 1) (hc : LinearMap.trace ℝ _ c = 1)
    (hd : LinearMap.trace ℝ _ d = 1) :
    LinearMap.trace ℝ S (LinearMap.id - (2 : ℝ) • (a + b + c + d)) =
      (finrank ℝ S : ℝ) - 8 := by
  rw [map_sub,map_smul,LinearMap.trace_id,map_add,map_add,map_add,ha,hb,hc,hd,smul_eq_mul]
  ring

variable (t : Triple G α X A B C) (d : Pair G D α)
include t d

theorem Triple.trace_value (f : Fourth G α A B C W) :
    LinearMap.trace ℝ _ (spin d t.a.1 * spin d t.b.1 * spin d t.c.1) =
      (multiplicity G α : ℝ) - 8 := by
  have e : spin d t.a.1 * spin d t.b.1 * spin d t.c.1 =
      LinearMap.id - (2 : ℝ) • (projection t.u + projection (d.unit_cliff t.a t.u) +
        projection (d.unit_cliff t.b t.u) + projection (d.unit_cliff t.c t.u)) := by
    apply LinearMap.ext
    intro Y
    apply Subtype.ext
    simp only [mul_apply_eq_comp,spin_apply,LinearMap.sub_apply,LinearMap.id_apply,
      LinearMap.smul_apply,LinearMap.add_apply,Submodule.coe_sub,Submodule.coe_smul_of_tower,
      Submodule.coe_add,projection,LinearMap.smulRight_apply,LinearMap.domRestrict_apply]
    exact t.action d f (Y := Y.val) Y.property
  rw [e]
  exact trace_four _ _ _ _ (projection_trace t.u) (projection_trace (d.unit_cliff t.a t.u))
    (projection_trace (d.unit_cliff t.b t.u)) (projection_trace (d.unit_cliff t.c t.u))

omit t in
theorem Pair.spin_square (w : UnitLowering G (α+α) W) :
    spin d w.1 * spin d w.1 = -1 := by
  apply LinearMap.ext
  intro Y
  apply Subtype.ext
  simp only [mul_apply_eq_comp,spin_apply,LinearMap.neg_apply,one_apply_eq_self,
    Submodule.coe_neg,d.square w.1 Y.property,w.2,neg_one_smul]

omit t in
theorem Pair.spin_anticommute (w : UnitLowering G (α+α) W)
    (a : UnitLowering G (α+α) A) (h : dot (α+α) W A = 0) :
    SemiconjBy (spin d w.1) (spin d a.1) (-(spin d a.1)) := by
  unfold SemiconjBy
  apply LinearMap.ext
  intro Y
  apply Subtype.ext
  simp only [mul_apply_eq_comp,spin_apply,LinearMap.neg_apply,Submodule.coe_neg]
  exact d.anticommute w.1 a.1 h Y.property

omit t d in
theorem multiplicity_from_trace {S : Type*} [AddCommGroup S] [Module ℝ S]
    [FiniteDimensional ℝ S] (w a b c : S →ₗ[ℝ] S) (n : ℕ)
    (s : w * w = -1) (ha : SemiconjBy w a (-a)) (hb : SemiconjBy w b (-b))
    (hc : SemiconjBy w c (-c)) (v : LinearMap.trace ℝ _ (a * b * c) = (n:ℝ) - 8) :
    n = 8 := by
  have move := (ha.mul_right hb).mul_right hc
  rw [neg_mul_neg,mul_neg] at move
  have h := LinearMap.trace_mul_comm ℝ (w * (a * b * c)) w
  rw [← mul_assoc w w,s,neg_one_mul,move.eq,mul_assoc,s,mul_neg_one,neg_neg,map_neg,v] at h
  exact_mod_cast (show (n : ℝ) = 8 by linarith)

theorem Triple.eight (f : Fourth G α A B C W) : multiplicity G α = 8 :=
  multiplicity_from_trace (spin d f.w.1) (spin d t.a.1) (spin d t.b.1) (spin d t.c.1)
    _ (d.spin_square f.w) (d.spin_anticommute f.w t.a f.wa)
    (d.spin_anticommute f.w t.b f.wb) (d.spin_anticommute f.w t.c f.wc) (t.trace_value d f)

end QINilpotent.PaperII.DoubleWall
