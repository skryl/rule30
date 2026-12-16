import Rule30.PentaTollEyeLatchCross

namespace Rule30.Penta.Toll.EyeLatch
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane.Slice
set_option maxHeartbeats 40000000
set_option exponentiation.threshold 290000
set_option maxRecDepth 9000
set_option Elab.async false
open Rule30.Two.Feedback hiding period
open Rule30.HiddenTile.Holly.Home (period)
open Rule30.Routing.Op (LeftEq)
open Rule30.Diagonal.Packets.Spatial (cone)
set_option maxRecDepth 5000
variable {x y : Row} {q b : Bool}

theorem certificate (y : Row) (q b : Bool) :
    Path (connect y q b) (test q b) := by
  apply paths _ (trials q b).1
  rw [starts]; exact front y q b

def Recovered (q b : Bool) := ∃a d,seals 69537 half0 (test q b).changed a d=true

theorem together (y : Row) (q b : Bool) (e : Recovered q b)
    (t : Nat) (i : Nat) (l : t<69537) (f : i<2) :
    run (run (connect y q b) 69537) t (-69537+↑t+↑i)=
    run (witness (connect y q b)) t (-69537+↑t+↑i) := by
  have r := halves (x:=run (board false false) 69537) (y:=witness (connect y q b))
    e (actual false false).half (certificate y q b).changed t l i f
  rw [←r,←run_add,←run_add]
  have a := rigid q b (69537+t) (by omega) i f
  unfold fixed at a
  rw [show (-139074:Int)+↑i+↑(69537+t:Nat) = -69537+↑t+↑i by omega] at a
  rw [a]
  have p : -139074+(i:Int)+↑(69537+t:Nat)= -69537+↑t+↑i := by omega
  rw [←p]
  apply cone
  intro j _
  rw [connect,if_neg (by omega)]


theorem unchanged (y : Row) {q b : Bool} (e : Recovered q b) :
    LeftEq (run (edit (connect y q b)) 69881) y := by
  let x := connect y q b
  have h := boundary (-69537) 69537 (earlier x) (fun t l i f => together y q b e t i l f)
  have k : LeftEq (run (run x 69537) 69537) y := by
    rw [←run_add]
    exact inserts y (rigid q b)
  rw [show 69881=344+69537 by decide,run_add]
  intro i l
  exact (h i (by omega)).symm.trans (k i l)

def extra (q b : Bool) := q || !b

theorem changedWord (q b : Bool) :
    (test q b).other=word (!(q ^^ b)) (extra q b) := by
  cases q <;> cases b <;> decide +kernel

theorem flipped (y : Row) {q b : Bool} (e : Recovered q b) :
    Five.Held (run (edit (connect y q b)) 69881) y (address (!(q ^^ b)) (extra q b)) := by
  have r := (certificate y q b).other
  rw [changedWord] at r
  exact ⟨unchanged y e,r⟩

end Rule30.Penta.Toll.EyeLatch
