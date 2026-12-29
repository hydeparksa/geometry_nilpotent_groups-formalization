module

public import QINilpotent.PaperII.Two.Exponents

/-! The two tests, their signs and the volume exponent all come from
one grading. We keep the signed full determinant until imposing the
orientation condition in the energy criterion. -/
@[expose] public section
namespace QINilpotent.PaperII.Two
open Module Set Bigrading Character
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
    {τ u : V ≃ₗ[ℝ] V} {J U : L →L[ℝ] L}
open Cartan
variable {P₁ : (L →L[ℝ] L) → ℝ} {η : ℝ}
    {F Q : (L →L[ℝ] L) → ℝ}

structure Data (H : Stratified e D i c) (x y : V) (r : Exponents) (η : ℝ)
    (F Q : (L →L[ℝ] L) → ℝ) : Prop where
  sign : η = 1 ∨ η = -1
  first : Table H x y F (fun s t => (s*t)^r.k) (fun s t => η*(s*t)^r.k)
  second : Table H x y Q r.pair (fun s t => r.sign η * r.pair s t)
  volume : ∀ ⦃a A⦄, Realises H a A → ∀ ⦃s t : ℝ⦄, s ≠ 0 → t ≠ 0 →
    ((a x = s • x ∧ a y = t • y) ∨ (a x = s • y ∧ a y = t • x)) →
    |A.det| = (|s| * |t|)^r.d

theorem data (h : Plane H x y) (f : H.tensor.first = ⊥) :
    ∃ r η F Q, Data H x y r η F Q := by
  obtain ⟨ι,_,b,w,d⟩ := h.grading
  obtain ⟨r,total,hk,hp⟩ := exponents d.profile.positive (red_parity h f d.profile).2
  obtain ⟨τ,J,j⟩ := swap_exists h
  have pos := r.pos
  have step := r.step
  have ne : ((r.u:ℤ), (r.v:ℤ)) ≠ ((r.u:ℤ),(r.v:ℤ)).swap := by
    intro t
    have e : (r.u:ℤ) = r.v := congrArg Prod.fst t
    unfold Exponents.u at e
    omega
  obtain ⟨_,_,_,z⟩ := Character.representative (p := (r.k,r.k)) h d
    (by intro t; have e : (r.k : ℤ) = 0 := congrArg Prod.fst t; omega) hk
  obtain ⟨_,_,_,v⟩ := Character.representative (p := (r.u,r.v)) h d
    (fun e => ne (by rw [e]; rfl)) hp
  obtain ⟨η,F,k,a⟩ := single z j
  have sk : r.sign η = 1 ∨ r.sign η = -1 := by
    unfold Exponents.sign
    split
    · exact .inl rfl
    · exact k
  obtain ⟨Q,g⟩ := paired v h j ne sk
  refine ⟨r,η,F,Q,k,?_,?_,?_⟩
  · simpa only [r.power_same] using a
  · have eq : pairPower (r.u,r.v) = r.pair := funext fun s => funext (r.power_pair s)
    rwa [eq] at g
  intro a A m s t hs ht c
  rw [← zpow_natCast,← total]
  rcases c with ⟨u,v⟩|⟨u,v⟩
  · exact Character.abs_det h d m hs ht u v
  have l : (τ*a) x = s • x := by change τ (a x) = _; rw [u,map_smul,j.right]
  have k : (τ*a) y = t • y := by change τ (a y) = _; rw [v,map_smul,j.left]
  have e := Character.abs_det h d (product j.realises m) hs ht l k
  rw [show (J*A).det = J.det * A.det from LinearMap.det_comp _ _,abs_mul,j.abs_det,one_mul] at e
  exact e

end QINilpotent.PaperII.Two
