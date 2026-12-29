module

public import QINilpotent.PaperII.Character.Table
public import QINilpotent.PaperII.Forms.Unimodular

/-! Volume is a homology test. On the two monomial components the
absolute determinant is determined by the common total exponent. -/
@[expose] public section
namespace QINilpotent.PaperII.Character
open Module Set Parity Bigrading
open scoped ContDiff

open Forms Variation Adapted Homology Retract
variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {n j : ℕ}
    {x y : V} {s t : ℝ} {ι : Type} [Fintype ι] {b : Basis ι ℝ L}
    {w : ι → Parity.Degree} {P : Multiset Parity.Degree}
    {p : Parity.Degree} {z : Chain L (n+1)} {α : Form L (n+1)}
    {τ u : V ≃ₗ[ℝ] V} {J U : L →L[ℝ] L}
open Cartan
variable {P₁ : (L →L[ℝ] L) → ℝ} {η : ℝ}

theorem top_test (H : Stratified e D i c) (u : Basis (Fin (n+1)) ℝ L) :
    HomologyTest e D (fun A => A.det) := by
  have t : Closed e (volumeForm u) := by
    have d : finrank ℝ L = n+1 := (finrank_eq_card_basis u).trans (Fintype.card_fin _)
    have sub : Subsingleton (Chain L (n+2)) :=
      (Module.finrank_zero_iff (R:=ℝ)).mp (by
        rw [Euler.chain_finrank,d,Nat.choose_eq_zero_of_lt (by omega)])
    apply ContinuousAlternatingMap.ext
    intro v
    exact DFunLike.congr_fun (Subsingleton.elim (simple v) 0) (ce e (volumeForm u))
  have g : formWeight e D H.dimension (volumeForm u) := by
    intro r hr
    rw [top_pull u,H.det_dilation hr]
  have eq : (fun A : L →L[ℝ] L => A.det) = minor (simple u) (volumeForm u) := by
    funext A
    rw [minor,top_pull u,map_smul,simple_apply,volume_self,smul_eq_mul,mul_one]
  rw [eq]
  exact HomologyTest.coeff (volume_cycle H u) t (volume_weight H u) g

theorem det_test (H : Stratified e D i c) :
    HomologyTest e D (fun A => A.det) := by
  by_cases k : 0 < finrank ℝ L
  · exact top_test H (finBasisOfFinrankEq ℝ L (Nat.sub_add_cancel k).symm)
  have ss : Subsingleton L := (Module.finrank_zero_iff (R:=ℝ)).mp (by omega)
  have eq : (fun A : L →L[ℝ] L => A.det) = (fun _ => (1:ℝ)) := by
    funext A
    rw [show A = 1 from ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _]
    exact LinearMap.det_id
  rw [eq]
  exact .const _

omit [FiniteDimensional ℝ L] in
theorem det_eigen (d : ∀ j, A (b j) = power s t (w j) • b j)
    (hs : s ≠ 0) (ht : t ≠ 0) : A.det = power s t (degrees w).sum := by
  classical
  have eq : LinearMap.toMatrix b b A.toLinearMap =
      Matrix.diagonal (fun j => power s t (w j)) := by
    ext j k
    rw [LinearMap.toMatrix_apply,show A.toLinearMap (b k) = _ from d k,
      map_smul,Basis.repr_self,Matrix.diagonal_apply,smul_apply]
    by_cases h : j = k <;> simp [h]
  change A.toLinearMap.det = power s t (∑ j, w j)
  rw [← LinearMap.det_toMatrix b,eq,Matrix.det_diagonal,power_sum hs ht]

theorem Swap.abs_det (r : Swap H x y τ J) : |J.det| = 1 := by
  have eq := congrArg ContinuousLinearMap.det r.square
  change (J.toLinearMap.comp J.toLinearMap).det = (LinearMap.id : L →ₗ[ℝ] L).det at eq
  rw [LinearMap.det_comp,LinearMap.det_id,← sq] at eq
  have t : |J.det|^2 = 1 := (sq_abs _).trans eq
  nlinarith [abs_nonneg J.det]

variable [FiniteDimensional ℝ V] in
theorem abs_det (h : Plane H x y) (d : Bigrading.Grading e (i x) (i y) b w)
    (m : Realises H a A) (hs : s ≠ 0) (ht : t ≠ 0) (hx : a x = s • x) (hy : a y = t • y) :
    |A.det| = (|s| * |t|)^(degrees w).sum.1 := by
  rw [det_eigen (diagonal d (bracket m) hs ht (on_first m hx) (on_first m hy)) hs ht,
    power,abs_mul,abs_zpow,abs_zpow,mul_zpow,sum_symmetric (h.symmetric d.profile)]

end QINilpotent.PaperII.Character
