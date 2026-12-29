module

public import QINilpotent.PaperI.ExampleStrips.Packet

/-! Elementary operations on the compactly supported strip functions. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Contact
open Module Set Filter Topology
open scoped ContDiff
open Heis Paths Metric


namespace Strip
variable {f g : Plane → ℝ} {w : Plane → Plane}

theorem fst (h : Strip w) : Strip (fun p => (w p).1) :=
  ⟨h.smooth.fst,fun x y => by rw [h.period x y],fun p hp => by simp [h.flat p hp]⟩

theorem snd (h : Strip w) : Strip (fun p => (w p).2) :=
  ⟨h.smooth.snd,fun x y => by rw [h.period x y],fun p hp => by simp [h.flat p hp]⟩

theorem add (h : Strip f) (k : Strip g) : Strip (fun p => f p + g p) :=
  ⟨h.smooth.add k.smooth,fun x y => by rw [h.period x y,k.period x y],
    fun p hp => by simp [h.flat p hp,k.flat p hp]⟩

theorem sub (h : Strip f) (k : Strip g) : Strip (fun p => f p - g p) :=
  ⟨h.smooth.sub k.smooth,fun x y => by rw [h.period x y,k.period x y],
    fun p hp => by simp [h.flat p hp,k.flat p hp]⟩

theorem mul (h : Strip f) (k : Strip g) : Strip (fun p => f p * g p) :=
  ⟨h.smooth.mul k.smooth,fun x y => by rw [h.period x y,k.period x y],
    fun p hp => by simp [h.flat p hp]⟩

theorem scale (h : Strip f) (r : ℝ) : Strip (fun p => r * f p) :=
  ⟨contDiff_const.mul h.smooth,fun x y => by rw [h.period x y],
    fun p hp => by simp [h.flat p hp]⟩

theorem det (h : Strip w) : Strip (fun p => Waves.det (fderiv ℝ w p)) := by
  have a := Strips.Pattern.direction Waves.i h
  have b := Strips.Pattern.direction Waves.j h
  exact (a.fst.mul b.snd).sub (a.snd.mul b.fst)

theorem row (h : Strip w) (l : Dual ℝ Plane) : Strip (fun p => l (w p)) :=
  ⟨l.toContinuousLinearMap.contDiff.comp h.smooth,fun x y => by rw [h.period x y],
    fun p hp => by simp [h.flat p hp]⟩

theorem drow (h : Strip w) (l : Dual ℝ Plane) (p v : Plane) :
    fderiv ℝ (fun x => l (w x)) p v = l (fderiv ℝ w p v) :=
  (Waves.line_derivative (h.row l).smooth p v).unique
    (l.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ (Waves.line_derivative h.smooth _ _))

end Strip

end QINilpotent.PaperI.Examples.Contact
