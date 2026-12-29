module

public import QINilpotent.PaperI.ExampleContact.Vertical

/-! The horizontal displacement and its primitive are both time times a smooth packet. The formula at zero gives the infinitesimal motion. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Contact
open Module Set Filter Topology
open scoped ContDiff
open Heis (Plane V area)
open Real Metric
open scoped NNReal
namespace Recipe
variable (D : Recipe) {t : ℝ} {p : Plane}

noncomputable def location (t : ℝ) (p : Plane) := (p.1,D.q t p)

noncomputable def field (t : ℝ) (p : Plane) : Plane :=
  (D.W (D.location t p),D.b p.2 * D.U (D.location t p))

noncomputable def central (t : ℝ) (p : Plane) :=
  D.H (D.location t p) - t * (D.field t p).1 * (D.field t p).2

noncomputable def move (t : ℝ) (p : Plane) : Plane := t • D.field t p

noncomputable def shift (t : ℝ) (p : Plane) : Heis.H :=
  ⟨(D.move t p).1,(D.move t p).2,t * D.central t p⟩

theorem smooth_loc (ht : |t| < D.δ) (p : Plane) :
    ContDiffAt ℝ ∞ (Function.uncurry D.location) (t,p) :=
  contDiffAt_snd.fst.prodMk (D.smooth_q ht p)

theorem packet : Packet D.δ D.field := by
  refine ⟨D.pos,?_,?_,?_⟩
  · intro t ht p
    have h := D.smooth_loc ht p
    have hb : ContDiffAt ℝ ∞ (fun z : ℝ × Plane => D.b z.2.2) (t,p) := by
      unfold b
      fun_prop
    exact (D.second.smooth.contDiffAt.comp _ h).prodMk
      (hb.mul (D.first.smooth.contDiffAt.comp _ h))
  · intro t _ x y
    simp [field,location,D.period,D.first.period x _,D.second.period x _]
  intro t ht p hp
  simp [field,location,D.edge ht hp,D.first.flat p hp,D.second.flat p hp]

theorem central_packet : Packet D.δ D.central := by
  refine ⟨D.pos,?_,?_,?_⟩
  · intro t ht p
    have h := D.packet.smooth t ht p
    exact (D.energy.smooth.contDiffAt.comp _ (D.smooth_loc ht p)).sub
      ((contDiffAt_fst.mul h.fst).mul h.snd)
  · intro t ht x y
    simp [central,location,D.period,D.energy.period x _,D.packet.period _ ht x y]
  intro t ht p hp
  simp [central,location,D.edge ht hp,D.packet.flat _ ht p hp,D.energy.flat p hp]

theorem zero (p : Plane) : D.field 0 p = (D.W p,D.b p.2 * D.U p) := by
  simp [field,location,D.q_zero]

theorem y (ht : |t| < D.δ) (p : Plane) : p.2 + (D.move t p).2 = D.q t p := by
  rw [move,field,Prod.smul_snd,smul_eq_mul,← mul_assoc]
  exact (D.apply ht p).symm

theorem moved (ht : |t| < D.δ) : Strip (D.move t) := by
  have h := D.packet.slice ht
  exact ⟨by have := h.smooth; unfold move; fun_prop,fun x y => congrArg (t • ·) (h.period x y),
    fun p hp => by simp [move,h.flat _ hp]⟩

theorem still (ht : |t| < D.δ) (hp : p.2 ∉ middle) : D.shift t p = 1 := by
  ext <;> simp [shift,(D.moved ht).flat p hp,D.central_packet.flat _ ht p hp]

end Recipe

end QINilpotent.PaperI.Examples.Contact
