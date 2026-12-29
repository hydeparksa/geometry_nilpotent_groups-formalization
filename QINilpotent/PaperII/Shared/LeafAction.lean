module

public import QINilpotent.PaperII.Shared.Vanishing

/-! Paper II §2, red:shift. Restrict a conjugated translation to a
leaf and base its image at the identity. Both Lipschitz bounds here
use the restricted ambient distance. -/
@[expose] public section
namespace QINilpotent.PaperII
open NNReal

variable {G : Type*} [Group G] {B : G ≃ G} {H : Subgroup G}

theorem carriesCosets.iff (h : carriesCosets B H) (x y : G) :
    x⁻¹*y ∈ H ↔ (B x)⁻¹ * B y ∈ H := by
  have eq := h x
  change x⁻¹*y ∈ H ↔ B y ∈ {z | (B x)⁻¹ * z ∈ H}
  rw [← eq]
  constructor
  · exact fun hy => ⟨y,hy,rfl⟩
  · rintro ⟨z,hz,he⟩
    exact B.injective he ▸ (show x⁻¹*z ∈ H from hz)

def shiftEquiv (B : G ≃ G) (b : G) : G ≃ G :=
  (B.symm.trans (Equiv.mulLeft b)).trans B

theorem shift_iff (h : carriesCosets B H) (b x y : G) :
    x⁻¹*y ∈ H ↔ (shift B b x)⁻¹ * shift B b y ∈ H := by
  unfold shift
  rw [← h.iff]
  simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  simpa using (h.iff (B.symm x) (B.symm y)).symm

def based (B : G ≃ G) (b x : G) : G ≃ G :=
  ((Equiv.mulLeft x).trans (shiftEquiv B b)).trans (Equiv.mulLeft (shift B b x)⁻¹)

theorem based_iff (h : carriesCosets B H) (b x y : G) : y ∈ H ↔ based B b x y ∈ H := by
  change y ∈ H ↔ (shift B b x)⁻¹ * shift B b (x*y) ∈ H
  rw [← shift_iff h,inv_mul_cancel_left]

def leafAction (h : carriesCosets B H) (b x : G) : H ≃ H :=
  (based B b x).subtypeEquiv (based_iff h b x)

theorem leafAction_apply (h : carriesCosets B H) (b x : G) (y : H) :
    (leafAction h b x y).val = (shift B b x)⁻¹ * shift B b (x*y.val) := rfl

variable [MetricSpace G] [IsIsometricSMul G G] {K J : ℝ≥0}

theorem leafAction_lip (h : carriesCosets B H) (b x : G)
    (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm) :
    LipschitzWith (K*J) (leafAction h b x) ∧ LipschitzWith (K*J) (leafAction h b x).symm := by
  have main (c y : G) : LipschitzWith (K*J) (based B c y) := by
    have bd := (isometry_mul_left (shift B c y)⁻¹).lipschitzWith.comp
      (hf.comp ((isometry_mul_left c).lipschitzWith.comp (hi.comp (isometry_mul_left y).lipschitzWith)))
    simpa only [one_mul,mul_one] using! bd
  constructor
  · exact LipschitzWith.of_dist_le_mul fun u v => (main b x).dist_le_mul u.val v.val
  · have inv : LipschitzWith (K*J) (based B b x).symm := by
      have bd := (isometry_mul_left x⁻¹).lipschitzWith.comp
        (hf.comp ((isometry_mul_left b⁻¹).lipschitzWith.comp
          (hi.comp (isometry_mul_left (shift B b x)).lipschitzWith)))
      simpa only [one_mul,mul_one,based,shiftEquiv,Equiv.symm_trans,Equiv.mulLeft_symm,
        inv_inv,Equiv.symm_symm] using! bd
    exact LipschitzWith.of_dist_le_mul fun u v => inv.dist_le_mul u.val v.val

variable {L V : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {D : Dilations G} [IsTopologicalGroup G]
    {P : Horizontal e D V} {E U : Submodule ℝ V}

def leafProjection (P : Horizontal e D V) (E : Submodule ℝ V) (x : P.H E) : E :=
  ⟨P.p x.val, P.project_I E (leaf_le_normalLeaf _ x.property)⟩

def affineLeaf (P : Horizontal e D V) (E U : Submodule ℝ V) : Prop :=
  ∀ (F : P.H E ≃ P.H E) (C J : ℝ≥0), LipschitzWith C F → LipschitzWith J F.symm →
    ∃ A : E →ₗ[ℝ] V ⧸ U, ∀ h,
      U.mkQL (P.p (F h).val) = U.mkQL (P.p (F 1).val) + A (leafProjection P E h)

theorem affineLeaf.line (aff : affineLeaf P E U) (h : carriesCosets B (P.H E))
    (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm) (b x : G) (v : V) (hv : v ∈ E) :
    ∃ d : V ⧸ U, ∀ t : ℝ, U.mkQL (P.p (shift B b (path P x v t))) =
      U.mkQL (P.p (shift B b x)) + t • d := by
  obtain ⟨f,i⟩ := leafAction_lip h b x hf hi
  obtain ⟨A,hA⟩ := aff _ _ _ f i
  refine ⟨A ⟨v,hv⟩,fun t => ?_⟩
  let l : P.H E := ⟨P.lift (t • v),P.mem_H E (E.smul_mem t hv)⟩
  have proj : leafProjection P E l = t • (⟨v,hv⟩ : E) := Subtype.ext (P.proj _)
  have unit : (leafAction h b x 1).val = 1 := by
    rw [leafAction_apply, Subgroup.coe_one, mul_one, inv_mul_cancel]
  have eq := hA l
  rw [leafAction_apply, P.add, P.inv, unit, P.one, map_zero, zero_add, proj, map_smul,
    map_add, map_neg, neg_add_eq_sub] at eq
  exact sub_eq_iff_eq_add'.mp eq

end QINilpotent.PaperII
