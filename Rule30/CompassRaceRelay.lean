import Rule30.CompassRaceGeometry

/-!
At a later confirmation, recover the earlier Ring controls from
the current upper suffix. Only the distance to the continuing ray
modulo 26 is relevant. No previous control reading is used.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Race
open HeadPilot (live)
open Pulse (Word)
open Ruler (frame)

def lag (p r : Int) := (r-p-8)%26/2
def address (p r j : Int) := r+1+(j-7-110*lag p r)%143
def sample (x : Row) (p r : Int) : Row := fun j => x (address p r j)

theorem within (p r j : Int) :
    r<address p r j ∧ address p r j≤r+143 := by
  unfold address;omega

theorem delay (a t : Nat) : lag (ray a t) (6+↑t)=((t:Int)-↑a)%13 := by
  unfold lag ray;omega

theorem carried (s a t : Nat) (j : Int) (h : 7≤j) :
    sample (run (live s) t) (ray a t) (6+↑t) j=frame (live s) a j := by
  let u := address (ray a t) (6+↑t) j-↑t
  have b : 7≤u := by
    have := within (ray a t) (6+↑t) j
    unfold u;omega
  have f : sample (run (live s) t) (ray a t) (6+↑t) j=frame (live s) t u := by
    rw [sample,frame]
    unfold u
    rw [Int.sub_add_cancel]
  rw [f,live,←Ruler.add,←Ruler.add,HeadPilot.rotate _ _ b,HeadPilot.rotate _ _ h]
  unfold u
  rw [address,delay,HeadPilot.tail,HeadPilot.tail]
  congr 2
  omega

def controls (x : Row) (p r : Int) :=
  let y := sample x p r
  (y 142,y 15,y 69,y 85,y 119)

theorem copied (s a t : Nat) :
    controls (run (live s) t) (ray a t) (6+↑t)=
      let y := frame (live s) a
      (y 142,y 15,y 69,y 85,y 119) := by
  unfold controls
  dsimp only
  rw [carried _ _ _ _ (by decide),carried _ _ _ _ (by decide),
    carried _ _ _ _ (by decide),carried _ _ _ _ (by decide),
    carried _ _ _ _ (by decide)]

theorem popped (j : Nat) (b : Bool) (w : Word) (t : Nat) :
    let a := 32*Ring.skip j b w
    let x := run (Ring.row j (b::w)) t
    let z := Ring.row (j+1) w
    controls x (ray a t) (6+↑t)=(z 142,z 15,z 69,z 85,z 119) := by
  dsimp only
  have z : frame (Ring.row j (b::w)) (32*Ring.skip j b w)=Ring.row (j+1) w :=
    Ring.afterPop ..
  unfold Ring.row at *
  rw [copied]
  simp only [z]

theorem current (s t : Nat) (j : Nat) (w : Word) (a : Nat)
    (g : frame (live s) a=Ring.row j w) (i : Nat) (h : i<3) :
    sample (run (live s) t) (ray a t) (6+↑t) (Ring.line i)=
      decide (j%3=i ∧ w.head?=some true) := by
  have p : 7≤Ring.line i := by unfold Ring.line;split <;> first | omega | split <;> omega
  rw [carried _ _ _ _ p,g,Ring.arm _ _ h]

end Rule30.Rotor.Front.Pair.Compass.Race
