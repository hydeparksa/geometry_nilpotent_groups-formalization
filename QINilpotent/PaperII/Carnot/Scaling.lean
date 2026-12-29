module

public import QINilpotent.PaperII.Carnot.Generation
public import QINilpotent.PaperII.Shared.Lifting

/-! The scaling law on the generators determines the composition of
positive dilations and their inverses. Thus an invariant subgroup
inherits dilations for the restricted metric. -/
@[expose] public section
namespace QINilpotent.PaperII

variable {G L V : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {D : Dilations G} {P : Horizontal e D V}

theorem generates.inverse (gen : generates P) {r : ℝ} (hr : 0 < r) (x : G) :
    D.δ r (D.δ r⁻¹ x) = x := by
  apply gen.unique (F := fun y => D.δ r (D.δ r⁻¹ y)) (by simp) _ x
  intro v g
  simp only [map_mul,Horizontal.lift,P.dilate (inv_pos.mpr hr),P.dilate hr,smul_inv_smul₀ hr.ne']

theorem generates.symm (gen : generates P) {r : ℝ} (hr : 0 < r) (x : G) :
    (D.δ r).symm x = D.δ r⁻¹ x := (D.δ r).symm_apply_eq.mpr (gen.inverse hr x).symm

theorem generates.multiply (gen : generates P) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (x : G) :
    D.δ r (D.δ s x) = D.δ (r*s) x := by
  apply (D.δ (r*s)).symm_apply_eq.mp
  apply gen.unique (F := fun y => (D.δ (r*s)).symm (D.δ r (D.δ s y))) (by simp) _ x
  intro v g
  simp only [map_mul,Horizontal.lift,P.dilate hs,P.dilate hr,smul_smul,
    ← P.dilate (mul_pos hr hs),MulEquiv.symm_apply_apply]

def invariant (D : Dilations G) (S : Subgroup G) : Prop :=
  ∀ r : ℝ, 0 < r → S.map (D.δ r).toMonoidHom = S

theorem generates.invariant (gen : generates P) {S : Subgroup G}
    (h : ∀ r : ℝ, 0 < r → ∀ x ∈ S, D.δ r x ∈ S) : invariant D S := by
  intro r hr
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact h _ hr y hy
  · exact fun hx => ⟨_,h _ (inv_pos.mpr hr) x hx,gen.inverse hr x⟩

namespace invariant
variable {S : Subgroup G} (h : invariant D S)

noncomputable def restrict : Dilations S where
  δ r := if hr : 0 < r then
    ((D.δ r).subgroupMap S).trans (MulEquiv.subgroupCongr (h r hr)) else MulEquiv.refl S
  scale := by
    intro r hr x y
    rw [dite_eq_left hr]
    exact D.scale hr x.val y.val

theorem restrict_apply {r : ℝ} (hr : 0 < r) (x : S) :
    (h.restrict.δ r x).val = D.δ r x.val := by
  simp only [restrict,dite_eq_left hr]
  rfl

end invariant
end QINilpotent.PaperII
