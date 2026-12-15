import Rule30.DoubleRelaySerialGate

/-!
Physical interface for an arbitrary stream of ten-command tables.
One common initialization pass writes the first payload pair.
The interface accepts a restart at any previously written packet.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Flow
open Two.Feedback
open Five.Guarded (after_after)

abbrev Commands := Nat → State → State

def operation (f : Commands) : Commands
  | 0 => load
  | i+1 => f i
def script (f : Commands) : Stream := fun i => table (operation f i)
def input (f : Commands) (b : Bool) := Stream.input (script f) (initialBit b)
def Gate (f : Commands) (i : Nat) (x : Row) (q : State) :=
  Five.Held (shift x (-308)) (supply 464 (Stream.tape (script f) (i+1))) (encode q)
def Path (f : Commands) (i : Nat) (x : Row) (s : Nat → State) :=
  ∀ n, Gate f (i+n) (run x (6566*n)) (s n)

variable {f : Commands} {i : Nat} {x y : Row} {s r : Nat → State} {q p : State} {b : Bool}

theorem regular (f : Commands) : Flash.Regular 10 (script f) := by
  intro i;rw [script,table];exact Five.Device.cost_map _

theorem write (h : Stream.Ready (script f) i x q) :
    Gate f i (run x 663) (operation f i q) := by
  have g := (script f i).device.run (Loop.released (p:=script f i) h.prepared h.2)
  change Five.Held (Recurrent.frame (port x 41) (script f i).device.cost)
    (supply (script f i).drift (Stream.tape (script f) (i+1)))
      ((script f i).device.action (label q)) at g
  rw [Loop.drift,regular f i,at533,Three.Cards.recurrent_after,after_after] at g
  have e : (script f i).device.action (label q)=encode (operation f i q) := by
    rw [script,table,Five.Device.apply_map,unlabel]
  rw [e] at g
  rw [Gate,align,Three.Cards.run_after,after_after]
  exact g

theorem loaded (f : Commands) (b : Bool) :
    Gate f 0 (run (input f b) 663) (pending b) := by
  have h := write (Stream.start (script f) (initialBit b))
  cases b <;> exact h

theorem Gate.arrival (h : Gate f i x q) :
    Stream.Ready (script f) (i+1) (run x 5903) q := by
  have u := Pent.send (q:=q) h
  dsimp only at u
  rw [align,after_after] at u
  rw [Three.Cards.run_after]
  exact u

theorem Gate.next (h : Gate f i x q) : Gate f (i+1) (run x 6566) (f i q) := by
  have e := write h.arrival
  rw [←run_add] at e
  exact e

theorem Gate.raw (h : Gate f i x q) : x (-301)=Serial.symbol q := by
  have g := h.data 7 (by decide)
  have e : ∀ q : State, (Five.packet (encode q)).testBit 7=Serial.symbol q := by decide +kernel
  exact g.symm.trans (e _)

theorem Gate.station (h : Gate f i x q) : Serial.head (run x 5903)=Serial.symbol q := by
  rw [←h.arrival.2.readout,Serial.head,Pent.read]
  generalize run x 5903 (-2)=a
  generalize run x 5903 7=b
  generalize run x 5903 18=c
  generalize run x 5903 27=d
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem Gate.common (h : Gate f i x q) (v : Gate f i y p) (j : Int) (l : j< -2) :
    run x 5903 j=run y 5903 j := by
  have e := (h.arrival.1 (j+2) (by omega)).trans (v.arrival.1 (j+2) (by omega)).symm
  rwa [shift,shift,show j+2+ -2=j by omega] at e

theorem Gate.switch (h : Gate f i x (pending b)) :
    Gate f i (flip x) (pending (!b)) := by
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

theorem Gate.path (h : Gate f i x (s 0)) (g : ∀ n, f (i+n) (s n)=s (n+1)) :
    Path f i x s := by
  intro n
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Nat.mul_succ,run_add,←g]
    exact ih.next

theorem Gate.seen (h : Gate f i x q) : Flash.Seen 10 (run x 455) q := by
  have u := opening (q:=q) h
  rw [align,after_after] at u
  exact Flash.seen u

theorem Gate.quiet (h : Gate f i x q) (v : q≠0) (t : Nat) (l : t<6566) :
    ¬emptyAlarm.fires (run x t) := by
  intro e
  by_cases u : t≤455+4379
  · exact v ((h.seen.window (by omega) u).mp e).2
  have g := h.next.seen
  rw [←run_add] at g
  exact absurd ((g.window (by omega) (by omega)).mp e).1 (by omega)

theorem Path.events (h : Path f i x s) (q : State) (t : Nat) :
    (alarm q).fires (run x t) ↔ ∃ n, t=6566*n+455 ∧ s n=q := by
  have u (n : Nat) : Flash.Seen 10 (run x (6566*n+455)) (s n) := by
    rw [run_add];exact (h n).seen
  constructor
  · intro e
    let n := (t+3924)/6566
    exact ⟨n,((u n).window (by unfold n;omega) (by unfold n;omega)).mp e⟩
  rintro ⟨n,rfl,e⟩
  exact (u n).read.mpr e

theorem Path.shared (h : Path f i x s) (v : Path f i y r) (n : Nat) (j : Int)
    (l : j< -2) : run x (6566*n+5903) j=run y (6566*n+5903) j := by
  rw [run_add,run_add]
  exact (h n).common (v n) j l

theorem Path.written (h : Path f 0 (run (input f b) 663) s) (n : Nat) :
    Gate f n (run (input f b) (Serial.writeTime n)) (s n) := by
  have e := h n
  rwa [Nat.zero_add,←run_add,Nat.add_comm] at e

theorem Path.absolute (h : Path f 0 (run (input f b) 663) s) (q : State) (t : Nat) :
    (alarm q).fires (run (input f b) t) ↔ ∃ n, t=Serial.seenTime n ∧ s n=q := by
  by_cases l : t<663
  · refine iff_of_false ?_ (by rintro ⟨n,e,_⟩;unfold Serial.seenTime at e;omega)
    have e := (loaded f b).seen
    rw [←run_add] at e
    exact fun a => absurd ((e.window (by omega) (by omega)).mp a).1 (by omega)
  rw [show t=663+(t-663) by omega,run_add,h.events]
  unfold Serial.seenTime
  exact ⟨fun ⟨n,u,v⟩ => ⟨n,by omega,v⟩,fun ⟨n,u,v⟩ => ⟨n,by omega,v⟩⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Flow
