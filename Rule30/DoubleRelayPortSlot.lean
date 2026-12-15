import Rule30.DoubleRelayPort

/-!
Follow the westbound written packet at sites −308 through −301,
its expansion at the Flash aperture and its return to the station.
A one-cell reversal exchanges word 1 with word 01 before expansion.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay
open Two.Feedback
open Five.Guarded (after_after)

def Ready (a : Phase) (i : Nat) (x : Row) (q : State) := Stream.Ready (board a) i x q
def Slot (a : Phase) (i : Nat) (x : Row) (q : State) :=
  Five.Held (shift x (-308)) (supply 464 (Stream.tape (board a) i)) (encode q)

def flip (x : Row) := Recurrent.toggle x (-301)
def pending (b : Bool) : State := if b then 2 else 1

variable {a : Phase} {i : Nat} {x : Row} {s q : State} {b : Bool}

theorem align (x : Row) : shift x (-308)=Five.Guarded.after x 0 308 := by
  funext j
  rw [Five.Guarded.after,shift,shift,Ruler.origin]
  apply congrArg x
  omega

theorem ready (a : Phase) (s : State) (i : Nat) :
    Ready a i (run (Stream.input (board a) s) (6566*i)) (state a s i) := by
  rw [←period]
  exact (Stream.execute _ _ _).1

theorem Ready.write (h : Ready a i x s) :
    Slot a (i+1) (run x 663) (action (control a i) s) := by
  have r : Stream.Ready (board a) i x s := h
  have g := (board a i).device.run (Loop.released (p:=board a i) r.prepared r.2)
  change Five.Held (Recurrent.frame (port x 41) (board a i).device.cost)
    (supply (board a i).drift (Stream.tape (board a) (i+1)))
      ((board a i).device.action (label s)) at g
  rw [Loop.drift,cost a i,at533,Three.Cards.recurrent_after,after_after] at g
  have l : (board a i).device.action (label s)=encode (action (control a i) s) := by
    rw [board,table,Five.Device.apply_map,unlabel]
  rw [l] at g
  rw [Slot,align,Three.Cards.run_after,after_after]
  exact g

theorem written (a : Phase) (s : State) (i : Nat) :
    Slot a (i+1) (run (Stream.input (board a) s) (6566*i+663)) (state a s (i+1)) := by
  rw [run_add,recur]
  exact (ready a s i).write

theorem Slot.seen (h : Slot a i x q) : Flash.Seen 10 (run x 455) q := by
  have f := opening (q:=q) h
  rw [align,after_after] at f
  exact Flash.seen f

theorem Slot.convert (h : Slot a i x q) : Ready a i (run x 5903) q := by
  have f := Pent.send (q:=q) h
  dsimp only at f
  rw [align,after_after] at f
  rw [Three.Cards.run_after]
  exact f

theorem Slot.next (h : Slot a i x q) :
    Slot a (i+1) (run x 6566) (action (control a i) q) := by
  have v := h.convert.write
  rw [←run_add] at v
  exact v

theorem Slot.returned (h : Slot a i x q) : Pent.read (run x 5903)=q :=
  h.convert.2.readout

theorem Slot.bit (h : Slot a i x (pending b)) :
    x (-301)=b ∧ run x 5903 7=b := by
  have v := h.data 7 (by decide)
  have e := h.convert.2.now 9 (by cases b <;> decide)
  cases b <;> exact ⟨v.symm,e⟩

theorem one (x : Row) (j : Int) : flip x j≠x j ↔ j= -301 := Recurrent.toggle_one _ _ _

theorem Slot.switched (h : Slot a i x (pending b)) : Slot a i (flip x) (pending (!b)) := by
  constructor
  · intro j hj
    rw [shift,flip,Recurrent.toggle,if_neg (by omega)]
    exact h.base j hj
  intro j hj
  have v := h.data j hj
  rw [shift] at v
  rw [shift,flip,Recurrent.toggle,←v]
  have eq : ∀ (b : Bool) (j : Fin 8),
      (if (0+(j.val:Int)+ -308= -301) then !(Five.packet (encode (pending b))).testBit j.val
        else (Five.packet (encode (pending b))).testBit j.val)=
          (Five.packet (encode (pending (!b)))).testBit j.val := by decide +kernel
  exact (eq b ⟨j,hj⟩).symm

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay
