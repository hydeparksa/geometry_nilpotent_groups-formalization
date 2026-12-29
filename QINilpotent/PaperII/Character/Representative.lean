module

public import QINilpotent.PaperII.Character.Cancellation
public import QINilpotent.PaperII.Bigrading.Plane

/-! Extract a genuine homogeneous cycle. It transforms under the entire
diagonal group by the indicated character, including sign changes. -/
@[expose] public section
namespace QINilpotent.PaperII.Character
open Module Set Parity Bigrading
open scoped ContDiff

open Forms Variation Adapted Homology Retract
variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {n j : ℕ}
    {x y : V} {s t : ℝ} {ι : Type} [Fintype ι] {b : Basis ι ℝ L}
    {w : ι → Parity.Degree} {P : Multiset Parity.Degree}
    {p : Parity.Degree} {z : Chain L (n+1)} {α : Form L (n+1)}

def Eigen (H : Stratified e D i c) (x y : V) (p : Parity.Degree)
    {l : ℕ} (z : Chain L l) : Prop :=
  ∀ ⦃a A⦄, Realises H a A → ∀ ⦃s t : ℝ⦄, s ≠ 0 → t ≠ 0 →
    a x = s • x → a y = t • y → pushChain A l z = power s t p • z

structure Representative (H : Stratified e D i c) (x y : V) (p : Parity.Degree)
    (j : ℕ) {n : ℕ} (z : Chain L (n+1)) : Prop where
  cycle : z ∈ cycles e D n j
  nonzero : z ∉ boundaries H n j
  eigen : Eigen H x y p z

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ L] in
theorem diagonal (d : Bigrading.Grading e (i x) (i y) b w)
    (br : ∀ v w, A (e.ad v w) = e.ad (A v) (A w))
    (hs : s ≠ 0) (ht : t ≠ 0) (hx : A (i x) = s • i x) (hy : A (i y) = t • i y)
    (l : ι) : A (b l) = power s t (w l) • b l :=
  End.mem_eigenspace_iff.mp (part_le br hs ht hx hy _ (d.mem l))

theorem representative (h : Plane H x y) (d : Bigrading.Grading e (i x) (i y) b w)
    (hp : p ≠ 0) (nz : coeff (degrees w) p.1 p.2 ≠ 0) :
    ∃ (n j : ℕ) (z : Chain L (n+1)), Representative H x y p j z := by
  let _ := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  obtain ⟨a,ma,k,l⟩ := h.scales 2 3 (by norm_num) (by norm_num)
  obtain ⟨A,m⟩ := realisation ma
  have act : ∀ r, A (b r) = code (w r) • b r :=
    diagonal d (bracket m) (by norm_num) (by norm_num) (on_first m k) (on_first m l)
  obtain ⟨n,z,hz,hc,hn⟩ := cycle_exists m act hp nz
  refine ⟨n,(p.1+p.2).toNat,z,⟨hc,?_⟩,?_,?_⟩
  · intro r hr α
    have u := simultaneous act (diagonal d (H.linear_ad hr) hr.ne' hr.ne'
      (H.linear_first hr x) (H.linear_first hr y)) hr.ne' hr.ne' hz
    obtain ⟨a,b,_⟩ := d.profile.positive.bounds nz
    rw [power, ← zpow_add₀ hr.ne', ← Int.toNat_of_nonneg (add_nonneg a b), zpow_natCast] at u
    exact DFunLike.congr_fun u α
  · intro hb
    obtain ⟨u,_,eq⟩ := boundaries_iff.mp hb
    exact hn ⟨u,eq⟩
  · intro a A m s t hs ht hx hy
    exact simultaneous act (diagonal d (bracket m) hs ht (on_first m hx) (on_first m hy)) hs ht hz

end QINilpotent.PaperII.Character
