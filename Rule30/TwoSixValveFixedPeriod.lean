import Rule30.TwoSixValveFixedRead

/-!
At each return the entire nonnegative suffix is restored
in the moving frame. The stationary left wall can pin the
detector without interfering with any future instruction.
-/
namespace Rule30.Two.Six.Valve.Rotor.Fixed
open Ruler (frame)
open Rule30.Rotor.Front.Pair.Compass.DoubleTape (Returns)
open Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Gapped (density)

def whenAt (x y n : Nat) := date (width x y+1) n

theorem restore (x y : Nat) : Returns (source x y) 0 (period (width x y+1)) := by
  let w := width x y
  have r : Returns (source x y) (cells w) 64 := by
    have zero (t : Nat) : frame (fun _ => false) t=(fun _ => false) := by
      induction t with
      | zero => exact Ruler.origin _
      | succ t ih => rw [Ruler.add,ih];rfl
    intro j l
    have g (i : Int) (h : (cells w:Int)≤i) : source x y i=(fun _ => false) i := blank h _ _
    rw [Ruler.same g 64 _ l,zero,g j l]
  have h := density r (by decide) ((span (w+1)+2)/3)
  intro j l
  exact h _ (by unfold span cells;omega)

theorem lap (x y n : Nat) : Ready (frame (source x y) (period (width x y+1)*n)) x y (width x y) := by
  have f (j : Int) (l : 0≤j) : frame (source x y) (period (width x y+1)*n) j=source x y j := by
    simpa only [Nat.add_zero,Ruler.origin] using (restore x y).repeatAt n 0 _ l
  refine ⟨Nat.lt_log2_self,?_,?_⟩
  · intro i l
    rw [f _ (by omega)]
    exact (ready x y).head i l
  intro i j l
  rw [f _ (by unfold address;omega)]
  exact (ready x y).store i j l

theorem snapshot {x y n : Nat} (g : Running x y n) :
    Shows (project (frame (source x y) (whenAt x y n))) (phase n) (state x y n) := by
  obtain ⟨a,b,c⟩ := current g
  rw [whenAt,date,atTime,Ruler.add,c]
  exact (lap ..).shows a b

theorem observation {x y n : Nat} (g : Running x y n) :
    let t := whenAt x y n
    Shows (project (fun j => run (encoder.row (input x y)) t (j+t))) (phase n) (state x y n) := by
  rw [physical]
  exact snapshot g

end Rule30.Two.Six.Valve.Rotor.Fixed
