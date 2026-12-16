import Rule30.PentaBridgeFilm
import Rule30.PentaBridgeDates

/-! Interpret the checked film as physical trajectories. Only the
29-bit source east of the common western strip varies with the tape. -/
namespace Rule30.Penta.Bridge
open Rotor.Front.Pair.Compass
open Queue.Fast (Top)
open Queue.Flare (Pin.past)
open Watched.Control.Motion.Vault (Ray.walk)
set_option Elab.async false

def source (b : Bool) : Row := fun j => (packed b).testBit (j+8801).toNat

theorem shared (b : Bool) (j : Int) (l : j< -27) :
    source b j=strip.testBit (j+8801).toNat := by
  rw [source,packed,Nat.testBit_or,Nat.testBit_shiftLeft,decide_eq_false (by omega)]
  rfl

theorem bottom (b : Bool) : Top (source b) (-8801) (packed b) := by
  intro i
  rw [source,show (-8801+↑i+8801:Int).toNat=i by omega]

theorem inputTop (b : Bool) : Top (source b) (-27) (rawBits b) := by
  have h := (bottom b).higher 8774
  rw [show (-8801:Int)+↑(8774:Nat) = -27 by decide,
    show packed b >>> 8774=rawBits b by cases b <;> decide +kernel] at h
  exact h

theorem keep (b : Bool) (u : Nat) (j : Int) (l : -27≤j-↑u) :
    run (source b) u j=run (raw b) u j := by
  let i := (j-↑u+27).toNat
  have e := ((inputTop b).run u i).trans (((cropped b).run u i).symm)
  rw [Ruler.frame,Ruler.frame,show (-27:Int)+↑i+↑u=j by unfold i;omega] at e
  exact e

theorem read (b : Bool) (u k : Nat) :
    run (source b) u (-8801+↑u+↑k)=(Ray.walk (packed b) u).testBit k := by
  rw [show (-8801:Int)+↑u+↑k= -8801+↑k+↑u by omega]
  exact (bottom b).run u k

private theorem agree (u : Nat) (l : u<7163) (k : Nat) (s : k<2) :
    run (source false) u (-8801+↑u+↑k)=run (source true) u (-8801+↑u+↑k) := by
  have h := congrArg (fun z : Nat => z.testBit k) (pass certificate u l).1
  have z : (3:Nat).testBit k=true :=
    (show ∀i : Fin 2,(3:Nat).testBit i.val=true by decide) ⟨k,s⟩
  simp only [Nat.testBit_and,z,Bool.and_true] at h
  rw [read,read,h]

theorem strict : Pin.past (source false) 7163 (-1638)=Pin.past (source true) 7163 (-1638) := by
  funext i
  have g := agree i.val i.isLt 0 (by decide)
  have f := agree i.val i.isLt 1 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at g
  simp only [Pin.past,Queue.Flare.Beam.past,
    show (-1638:Int)-↑(7163:Nat)= -8801 by decide]
  exact Prod.ext g f

theorem gates (b : Bool) (u : Nat) (l : u<4387) :
    run (source b) (2776+u) (2749-↑u-1)=false := by
  let n := 2776+u
  let k := 2*(7163-n)-1
  have h := (pass certificate n (by unfold n;omega)).2 (by unfold n;omega)
  rw [Nat.testBit_or,Bool.or_eq_false_iff] at h
  rw [show (2749:Int)-↑u-1= -8801+↑n+↑k by unfold k n;omega,read]
  cases b
  · exact h.1
  exact h.2

theorem result (b : Bool) : run (source b) 7163 (-1638)=b := by
  have z := read b 7163 0
  rw [show (-8801:Int)+↑(7163:Nat)+↑(0:Nat)= -1638 by decide] at z
  rw [z]
  cases b
  · exact (last certificate).1
  exact (last certificate).2

end Rule30.Penta.Bridge
