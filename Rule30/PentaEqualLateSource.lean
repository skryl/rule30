import Rule30.PentaEqualLoss
import Rule30.PentaEqualPeriod
import Rule30.FlareEchoDelayFilm

/-! Delay a trial by arbitrarily many complete periods of the
38-cell source. The genuine head, appendant reads, and all earlier
echoes remain on the same autonomous orbit, shifted in space.
The preparation immediately west of the source can depend on its bits. -/
namespace Rule30.Penta.Equal.Retry.Late
open Rotor.Front.Pair.Compass
open Queue.Flare
open Bridge (q stepSize)
open Echo.Delay (spread offset Repeats)
open Pin.Passage (Verdict pair)
set_option Elab.async false
set_option maxRecDepth 1024
set_option maxHeartbeats 500000
variable {x y w b : Bool}

theorem turn (x y : Bool) (i : Int) (h : 5309139≤i) :
    run (row x y) 16384 (i+16384)=row x y i := by
  have p : -36≤i-shift := by rw [geometry.2.1];omega
  have g := Veil.Past.same q (phase x y) 3 0 (i-shift)
    (by rw [show q.tap (Veil.rank 3)= -36 from taps 3];exact p)
  rw [show Veil.Past.time q (0+Veil.period 3)=16384 from rfl,
      show Veil.Past.time q 0=0 from rfl,Int.natCast_zero,Int.add_zero,
      show (↑(16384:Nat):Int)=16384 from rfl] at g
  have a := retained x y 16384 (i-shift+16384) (by omega)
  have b := retained x y 0 (i-shift) (by omega)
  rw [show i-shift+16384+shift=i+16384 by omega] at a
  rw [run,run,Int.sub_add_cancel] at b
  have z (r : Row) : run r 0=r := rfl
  rw [z] at g
  rw [a,b,raw]
  exact g

def wait (n : Nat) := 16384*n
def row (n : Nat) (x y : Bool) :=
  Echo.Delay.install (Retry.row x y) 5309139 (wait n)

theorem recurs (n : Nat) (x y : Bool) : Repeats (Retry.row x y) 5309139 (wait n) :=
  Repeats.mul (d:=16384) (fun i l => turn x y i l) n

theorem setup (n : Nat) (x y : Bool) (j : Int) :
    run (row n x y) (wait n) (j+spread (wait n))=Retry.row x y j := by
  rw [row,(recurs n x y).prepared,Beam.east,Int.add_sub_cancel]

theorem common (n : Nat) (x y c d : Bool) (j : Int) (l : j<5309139 ∨ 5309176<j) :
    run (row n x y) (wait n) (j+spread (wait n))=
      run (row n c d) (wait n) (j+spread (wait n)) := by
  rw [setup,setup,shared _ _ _ _ _ l]

theorem literal (n : Nat) (x y : Bool) (i : Nat) :
    row n x y (5309139+↑i+offset (wait n))=(bits x y).testBit i := by
  rw [row,(recurs n x y).initial (by omega),Retry.row,←geometry.1,
    Tidepool.literal _ _ _ (by omega),data,
    show (↑i:Int)-36= -36+↑i by omega,cropped]

theorem east (n : Nat) (x y : Bool) (j : Int)
    (h : 5309176+offset (wait n)<j) : row n x y j=false := by
  let i := (j-5309139-offset (wait n)).toNat
  have e : j=5309139+↑i+offset (wait n) := by unfold i;omega
  rw [e,literal]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show bits x y<2^38 by
    cases x <;> cases y <;> decide) (Nat.pow_le_pow_right (by decide) (by omega)))

theorem retained (n : Nat) (x y : Bool) (u : Nat) (j : Int) (p : -36≤j-↑u) :
    run (row n x y) u (j+shift+offset (wait n))=run (raw x y) u j := by
  rw [row,(recurs n x y).kept _ _ (by rw [geometry.2.1];omega),Retry.retained _ _ _ _ p]

theorem heads (n : Nat) (x y : Bool) (i : Fin 3) (h : tape x y i.val≠[]) :
    run (row n x y) (epoch x y i.val) (position x y i.val+shift+offset (wait n))=
      (tape x y i.val).head?.getD false := by
  rw [retained]
  · exact sample x y i h
  have : dist i.val≤36 := (show ∀j : Fin 3,dist j.val≤36 by decide) i
  unfold position;omega

theorem writes (n : Nat) (x y : Bool) (j : Fin 2) :
    run (row n x y) (8*Veil.due 2 (2+j.val) 1)
      (-↑(dist (2+j.val))+↑(8*Veil.due 2 (2+j.val) 1)+shift+offset (wait n))=
        key x y (2+j.val) := by
  rw [retained]
  · exact cost x y j
  have : dist (2+j.val)≤36 := (show ∀i : Fin 2,dist (2+i.val)≤36 by decide) j
  omega

theorem echoes (n : Nat) (h : (x || y)=true) (m : Nat) :
    run (row n x y) (issue x y+2048*m) (whereAt x y+↑(2048*m:Nat)+offset (wait n))=true := by
  have p : whereAt x y=5309148+↑(issue x y) := by
    rw [whereAt,sourceSite,geometry.2.2.1];omega
  rw [row,(recurs n x y).kept _ _ (by omega),repeats h]

theorem carrier (n : Nat) (x y : Bool) (t : Nat) :
    run (row n x y) t (5309148+↑t+offset (wait n))=Retry.carrier x y t :=
  (recurs n x y).kept _ _ (by omega)

end Rule30.Penta.Equal.Retry.Late
