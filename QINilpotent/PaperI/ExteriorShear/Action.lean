module

public import QINilpotent.PaperI.ExteriorShear.Diagonal
public import QINilpotent.PaperI.TransportCurl.Row

/-! The shear is an ordinary character, and the second marking is
invariant on the full ambient action (eq:noJ). -/
@[expose] public section
namespace QINilpotent.PaperI
open Set Module Filter Topology


namespace Exterior
open Mark Detection Scaling Loops
variable {M U : Type*} [LieRing M] [LieAlgebra ℝ M] [AddCommGroup U] [Module ℝ U]
    {I : LieIdeal ℝ M} (V : Piece I (second I) U) (p : Dual ℝ M)
    (kill : ∀ a ∈ fourth I, p a = 0)
    {n : ℕ} (A : Ordered.Diagonal (tensor V p) (Fin n))
variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {B : L →ₗ[ℝ] M}
    (b : FirstMap e B I) (hc : Central I)
    (image : ∀ a v, V.act B a v ∈ (tensor V p).first)

variable (B) in
noncomputable def shear (i : Fin n) : Dual ℝ L :=
  (A.p i).comp ((V.act B).flip (A.e i))

theorem shear_inner (i : Fin n) {a : L} (ha : a ∈ FirstMap.inner B I) :
    shear V p A B i a = 0 := by
  change A.p i (V.act B a (A.e i)) = 0
  rw [FirstMap.action_zero V ha,map_zero]

include kill hc image

theorem shear_apply (i : Fin n) (a : L) (v : U) :
    A.p i (V.act B a v) = shear V p A B i a * A.x i v :=
  (lifted V p A kill).shear_apply B hc (lifted_zero V p kill A B image) i a v

include A in
theorem passive_image (a : L) {v : U} (hv : v ∈ (tensor V p).first) :
    V.act B a v ∈ (tensor V p).common := by
  refine (A.common _).mpr ⟨(A.first _).mp (image _ _),fun j => ?_⟩
  rw [shear_apply V p kill A hc image,(A.first _).mp hv j,mul_zero]

include b in
theorem shear_ad [LieModule.IsNilpotent M M] (i : Fin n) (a d : L) :
    shear V p A B i (e.ad a d) = 0 := by
  change A.p i (V.act B (e.ad a d) (A.e i)) = 0
  have eq := (V.coeff B b.curv).lie a d (A.e i)
  change V.act B a (V.act B d _) = V.act B (e.ad a d) _ + V.act B d (V.act B a _) at eq
  rw [← sub_eq_of_eq_add eq,map_sub,shear_apply V p kill A hc image,
    shear_apply V p kill A hc image,regular_zero V p A B image,
    regular_zero V p A B image,mul_zero,mul_zero,sub_zero]

theorem no_second (X : L) {y : M} (hy : y ∈ second I) :
    psi V p ⁅B X,y⁆ = 0 := by
  have r : Transport.Reading I p B := ⟨kill,fun _ z hz => by rw [hc _ z hz,map_zero]⟩
  ext v
  have he := r.intertwines V X v y hy
  have z : Transport.read V p (V.act B X v) y = 0 := psi_kill V p kill hy (image _ _)
  rw [z,add_zero] at he
  exact he

include b in
theorem noJ [LieModule.IsNilpotent M M] (x : M) {y : M} (hy : y ∈ second I) :
    psi V p ⁅x,y⁆ = 0 := by
  obtain ⟨X,hX⟩ := b.onto x
  have he := hc.commute hX hy
  rw [sub_lie,sub_eq_zero] at he
  rw [he,no_second V p kill hc image _ hy]

end Exterior

end QINilpotent.PaperI
