module

public import QINilpotent.PaperI.FlagRigidity.Columns
public import QINilpotent.Common.Polynomial.Primitive

/-! A trilinear difference quotient. On the diagonal this is precisely the infinitesimal test. -/
@[expose] public section
namespace QINilpotent.PaperI.Flag
open Module Set

variable {V Z : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup Z] [Module ℝ Z] {ι : Type*} {t : Triple V Z}
namespace Balance
variable (p : Balance t) (e : Basis ι ℝ V) (P : (ι → V) →ₗ[ℝ] (ι → V))

def diff (u : ι → V) : (ι → V) →ₗ[ℝ] (p.forbidden e → Z) where
  toFun := fun L a =>
    t.T (L a.val.1) (u a.val.2.1) (u a.val.2.2) +
    t.T (P u a.val.1) (L a.val.2.1) (u a.val.2.2) +
    t.T (P u a.val.1) (P u a.val.2.1) (L a.val.2.2)
  map_add' := by
    intro L R
    funext a
    simp
    abel
  map_smul' := by
    intro c L
    funext a
    simp [smul_add]

theorem diff_sub (u : ι → V) (a : p.forbidden e) :
    p.diff e P u (u - P u) a = t.T (u a.val.1) (u a.val.2.1) (u a.val.2.2) -
      t.T (P u a.val.1) (P u a.val.2.1) (P u a.val.2.2) := by
  simp only [diff,LinearMap.coe_mk,AddHom.coe_mk,Pi.sub_apply,map_sub]
  abel

theorem poly_diff [FiniteDimensional ℝ V] [Fintype ι] (L : ι → V) :
    PolynomialMap (fun u => (P.prod (p.diff e P u)) L) := by
  classical
  have v (i : ι) : PolynomialMap (fun u : ι → V => u i) :=
    PolynomialMap.linear (LinearMap.proj (R := ℝ) (φ := fun _ : ι => V) i)
  have w (i : ι) : PolynomialMap (fun u => P u i) := (v i).comp (.linear P)
  have m : PolynomialMap (fun u => p.diff e P u L) := by
    apply PolynomialMap.pi
    rintro ⟨⟨i,j,k⟩,_⟩
    exact .add (.add ((v j).bilinear (v k) (t.T (L i)))
      (((w i).bilinear (.const (L j)) t.T).bilinear (v k) LinearMap.id))
      (((w i).bilinear (w j) t.T).bilinear (.const (L k)) LinearMap.id)
  exact (PolynomialMap.const (P L)).pair m

end Balance

end QINilpotent.PaperI.Flag
