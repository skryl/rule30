import Rule30.TwoSixValveJointRead

/-!
The live registers and control return together after a
fixed number of ticks for each binary width.
-/
namespace Rule30.Two.Six.Valve.Rotor.Joint
open Ruler (frame)
open Rule30.Rotor.Front.Pair.Compass.DoubleTape (Returns)
open Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Gapped (density)

def period (w : Nat) := 64*4^((cells w+6)/3)
def date (w n : Nat) := period w*(n/4)+tick (phase n)
def whenAt (x y n : Nat) := date (width x y) n

theorem later (w n : Nat) : date w n<date w (n+1) := by
  have l : 64≤period w := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  unfold date
  have b (i : Nat) : tick (phase i)≤12 := by
    unfold tick phase
    repeat' first | omega | split
  by_cases g : (n+1)/4=n/4
  · rw [g]
    apply Nat.add_lt_add_left
    have f := Rotor.later w n
    rw [Rotor.date,Rotor.date,atTime,atTime,g] at f
    unfold tick
    split <;> split <;> omega
  rw [show (n+1)/4=n/4+1 by omega,Nat.mul_succ]
  have := b n
  omega

theorem restore (x y : Nat) : Returns (source x y) (-4) (period (width x y)) := by
  let w := width x y
  have r : Returns (source x y) (cells w) 64 := by
    have zero (t : Nat) : frame (fun _ => false) t=(fun _ => false) := by
      induction t with
      | zero => exact Ruler.origin _
      | succ t ih => rw [Ruler.add,ih];rfl
    intro j l
    have g (i : Int) (h : (cells w:Int)≤i) : source x y i=(fun _ => false) i := blank h
    rw [Ruler.same g 64 _ l,zero,g j l]
  have h := density r (by decide) ((cells w+6)/3)
  intro j l
  exact h _ (by omega)

theorem lap (x y n : Nat) : Ready (frame (source x y) (period (width x y)*n)) x y (width x y) := by
  have f (j : Int) (l : -4≤j) : frame (source x y) (period (width x y)*n) j=source x y j := by
    simpa only [Nat.add_zero,Ruler.origin] using (restore x y).repeatAt n 0 _ l
  refine ⟨Nat.lt_log2_self,?_,?_⟩
  · intro i l
    rw [f _ (by omega)]
    exact (ready x y).top i l
  intro i j l
  rw [f _ (by unfold address;omega)]
  exact (ready x y).store i j l

theorem snapshot {x y n : Nat} (g : Running x y n) :
    Shows (frame (source x y) (whenAt x y n)) (phase n) (state x y n) := by
  obtain ⟨a,b,c⟩ := current g
  rw [whenAt,date,Ruler.add,c]
  exact (lap ..).shows a b

end Rule30.Two.Six.Valve.Rotor.Joint
