import Rule30.ForwardLoomBraidBell110LatchAlarm

namespace Rule30.ForwardLoom.Braid.Bell110Dock.East.Link.Latch
open Rule30.HiddenTile
open Pulse110 (Phase stored)
open Bell110 (Ready lap)
open Rule30.Packet (Has agree)
open Routing.Op (LeftEq readied)
open Holly.Home (low pulse label rail)
open Rotor.Front.Pair.Compass (stock)
/-- All six sites occur on the original orbit. -/
def probe (x : Row) (k : Nat) := answer (face (run x (period*k)))
def Silent (x : Row) (k : Nat) := ∀j,j<k → probe x j=.listen
def Fires (x : Row) (k : Nat) := Silent x k ∧ probe x k=.ring
def Disarms (x : Row) (k : Nat) := Silent x k ∧ probe x k=.sleep

variable {x : Row} {k : Nat}

theorem physical (x : Row) (k : Nat) :
    probe x k = code (Plan.Packed.pack (fun i => run x (period*k+10055) (8+↑i)) 6) := by
  unfold probe answer bits face
  rw [run_add]
  have e : (fun i : Nat => view (run (run x (period*k)) 10055) 6 (2+↑i)) =
      (fun i : Nat => run (run x (period*k)) 10055 (8+↑i)) := by
    funext i
    rw [view,show (6:Int)+(2+↑i)=8+↑i by omega]
  rw [e]

theorem resultOff (x : Row) : result false x=answer x := rfl
theorem outputOff (x : Row) : output false x=byte (answer x) := rfl

theorem Live.listen (h : Live x .listen) : Live (run x period) (answer (face x)) := by
  have g := h.next (b:=false)
  rw [resultOff] at g
  exact g

theorem Live.waiting (h : Live x .listen) (q : Silent x k) :
    Live (run x (period*k)) .listen := by
  induction k with
  | zero => simpa [run] using h
  | succ k ih =>
    have g := (ih (fun j l => q j (by omega))).listen
    rw [←run_add,←Nat.mul_succ] at g
    have m := q k (by omega)
    rw [probe] at m
    simpa only [m] using g

theorem Live.hit (h : Live x .listen) (q : Fires x k) :
    Live (run x (period*(k+1))) .ring := by
  have g := (h.waiting q.1).listen
  have m := q.2
  rw [probe] at m
  rw [←run_add,←Nat.mul_succ,m] at g
  exact g

theorem Live.off (h : Live x .listen) (q : Disarms x k) :
    Live (run x (period*(k+1))) .sleep := by
  have g := (h.waiting q.1).listen
  have m := q.2
  rw [probe] at m
  rw [←run_add,←Nat.mul_succ,m] at g
  exact g

theorem Live.dispatch (h : Live x .listen) (q : Silent x k) :
    Has (run x (period*k+10063)) 0 8 (byte (probe x k)) := by
  rw [run_add]
  have g := ((h.waiting q).round (b:=false)).gate.2
  rw [outputOff] at g
  rw [probe]
  exact g

theorem Live.fresh (h : Live x .listen) (q : Silent x k) :
    Has (run x (period*k+10055)) (-8) 14 1666 ∧
    Has (run x (period*k+10055)) 6 2 2 := by
  have a := (h.waiting q).round (b:=false)
  have r := (readied safe (y:=Bell110.send.load deck) a.front).1
  rw [run_add]
  constructor
  · intro i l
    have w := r i l
    change (1666:Nat).testBit i=run (run x (period*k)) 10055 (6+(-14+↑i)) at w
    rwa [show (6:Int)+(-14+↑i)= -8+↑i by omega] at w
  intro i l
  have w := a.packet i l
  change (2:Nat).testBit i=run (run x (period*k)) 10055 (6+(0+↑i)) at w
  simpa using w

end Rule30.ForwardLoom.Braid.Bell110Dock.East.Link.Latch
