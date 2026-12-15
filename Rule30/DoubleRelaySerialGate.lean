import Rule30.DoubleRelaySerialSource

/-!
Every returning head bit is the same fixed digit of the newly
computed eight-site answer. The generic station then routes the
answer to the next instruction under a common lower tape.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Serial
open Two.Feedback
open Five.Guarded (after_after)

def operation (d : Data) : Nat → (State → State)
  | 0 => load
  | i+1 => step d i

def script (d : Data) : Stream := fun i => table (operation d i)
def input (d : Data) (b : Bool) : Row := Stream.input (script d) (initialBit b)

def Gate (d : Data) (i : Nat) (x : Row) (q : State) :=
  Five.Held (shift x (-308)) (supply 464 (Stream.tape (script d) (i+1))) (encode q)

def head (x : Row) := x (-2) && x 7 && (x 18 || !x 27)

def writeTime (i : Nat) := 6566*i+663
def seenTime (i : Nat) := 6566*i+1118
def returnTime (i : Nat) := 6566*(i+1)

variable {d : Data} {i : Nat} {x y : Row} {s q : State} {b : Bool}

theorem regular (d : Data) : Flash.Regular 10 (script d) := by
  intro i;rw [script,table];exact Five.Device.cost_map _

theorem write (h : Stream.Ready (script d) i x s) :
    Gate d i (run x 663) (operation d i s) := by
  have g := (script d i).device.run (Loop.released (p:=script d i) h.prepared h.2)
  change Five.Held (Recurrent.frame (port x 41) (script d i).device.cost)
    (supply (script d i).drift (Stream.tape (script d) (i+1)))
      ((script d i).device.action (label s)) at g
  rw [Loop.drift,regular d i,at533,Three.Cards.recurrent_after,after_after] at g
  have e : (script d i).device.action (label s)=encode (operation d i s) := by
    rw [script,table,Five.Device.apply_map,unlabel]
  rw [e] at g
  rw [Gate,align,Three.Cards.run_after,after_after]
  exact g

theorem loaded (d : Data) (b : Bool) :
    Gate d 0 (run (input d b) 663) (pending b) := by
  have h := write (Stream.start (script d) (initialBit b))
  cases b <;> exact h

theorem Gate.arrival (h : Gate d i x q) :
    Stream.Ready (script d) (i+1) (run x 5903) q := by
  have f := Pent.send (q:=q) h
  dsimp only at f
  rw [align,after_after] at f
  rw [Three.Cards.run_after]
  exact f

theorem Gate.seen (h : Gate d i x q) : Flash.Seen 10 (run x 455) q := by
  have f := opening (q:=q) h
  rw [align,after_after] at f
  exact Flash.seen f

theorem Gate.next (h : Gate d i x q) : Gate d (i+1) (run x 6566) (step d i q) := by
  have u := write h.arrival
  rw [←run_add] at u
  exact u

theorem Gate.raw (h : Gate d i x q) : x (-301)=symbol q := by
  have g := h.data 7 (by decide)
  have e : ∀ q : State, (Five.packet (encode q)).testBit 7=symbol q := by decide +kernel
  exact g.symm.trans (e _)

theorem Gate.station (h : Gate d i x q) : head (run x 5903)=symbol q := by
  rw [←h.arrival.2.readout,head,Pent.read]
  generalize run x 5903 (-2)=r
  generalize run x 5903 7=s
  generalize run x 5903 18=t
  generalize run x 5903 27=u
  cases r <;> cases s <;> cases t <;> cases u <;> decide

theorem Gate.common (h : Gate d i x q) (v : Gate d i y s) (j : Int) (l : j< -2) :
    run x 5903 j=run y 5903 j := by
  have e := (h.arrival.1 (j+2) (by omega)).trans (v.arrival.1 (j+2) (by omega)).symm
  rwa [shift,shift,show j+2+ -2=j by omega] at e

theorem Gate.switch (h : Gate d i x (pending b)) :
    Gate d i (flip x) (pending (!b)) := by
  constructor
  · intro j hj
    rw [shift,flip,Recurrent.toggle,if_neg (by omega)]
    exact h.base j hj
  intro j hj
  have v := h.data j hj
  rw [shift] at v
  rw [shift,flip,Recurrent.toggle,←v]
  have eq : ∀ (c : Bool) (j : Fin 8),
      (if (0+(j.val:Int)+ -308= -301) then !(Five.packet (encode (pending c))).testBit j.val
        else (Five.packet (encode (pending c))).testBit j.val)=
          (Five.packet (encode (pending (!c)))).testBit j.val := by decide +kernel
  exact (eq b ⟨j,hj⟩).symm

theorem Gate.stable (h : Gate d i x (pending b)) (u : 2≤atPhase d i)
    (v : atPhase d i<span d+2) :
    Gate d (i+1) (run (flip x) 6566) (step d i (pending b)) := by
  have e : step d i (pending (!b))=step d i (pending b) := by
    simp only [step,command,if_neg (show atPhase d i≠0 by omega),
      if_neg (show atPhase d i≠span d+2 by omega)]
    cases b <;> rfl
  rw [←e]
  exact h.switch.next

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Serial
