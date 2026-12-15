import Rule30.DoubleRelayPortConsume

/-!
One common initialization pass reads a single seed cell. It writes
one of two nonempty words and supplies the same cyclic command tape.
The cyclic tag simulation starts at the written packet.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay
open Two.Feedback
open Five.Guarded (after_after)

def load (q : State) : State := if q=0 then 1 else 2
def setup (a : Phase) : Stream
  | 0 => table load
  | j+1 => board a j
def initialBit (b : Bool) : State := if b then 4 else 0
def launch (a : Phase) (b : Bool) := Stream.input (setup a) (initialBit b)

theorem initialChange (a : Phase) (j : Int) :
    launch a false j≠launch a true j ↔ j= -2 := Stream.single _ _

theorem setupFixed (a : Phase) : Stream.Repeats (setup a) 1 3 := by
  refine ⟨by decide,?_⟩
  rintro (_|i) hi
  · omega
  rw [show i+1+3=i+3+1 by omega,setup,setup]
  exact (fixed a).2 i (by omega)

theorem setupCost (a : Phase) : Flash.Regular 10 (setup a) := by
  rintro (_|i)
  · rw [setup,table];exact Five.Device.cost_map _
  exact cost a i

def launchCode (a : Phase) :=
  Stream.compile (setup a) 1 3 (fun w => initialBit (w.headD false))

theorem launchRow (a : Phase) (b : Bool) : (launchCode a).row [b]=launch a b := by
  rw [launchCode,(setupFixed _).built];rfl

theorem launchBound (a : Phase) (b : Bool) :
    ((launchCode a).data [b]).length+(launchCode a).left.bits.length≤26310+2^52528 := by
  have h := Stream.budget (setup a) 1 3 (fun w => initialBit (w.headD false)) [b]
  dsimp only at h
  rw [(setupCost a).clock,show 2+Flash.period 10*(1+3)+44=26310 by decide,
    show 2*(Flash.period 10*(1+3))=52528 by decide] at h
  exact h

theorem setupTape (a : Phase) : Stream.tape (setup a) 1=Stream.tape (board a) 0 := by
  have g (i n : Nat) :
      Stream.build (setup a) (i+1) n=Stream.build (board a) i n := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih => rw [Stream.build,Stream.build,setup,ih]
  funext j
  exact congrFun (g 0 _) j

theorem loaded (a : Phase) (b : Bool) :
    Slot a 0 (run (launch a b) 663) (pending b) := by
  have v := Stream.start (setup a) (initialBit b)
  have g := (setup a 0).device.run (Loop.released (p:=setup a 0) v.prepared v.2)
  change Five.Held (Recurrent.frame (port (launch a b) 41) (setup a 0).device.cost)
    (supply (setup a 0).drift (Stream.tape (setup a) 1))
      ((setup a 0).device.action (label (initialBit b))) at g
  rw [Loop.drift,setupCost a 0,setupTape,at533,Three.Cards.recurrent_after,after_after] at g
  have e : (setup a 0).device.action (label (initialBit b))=encode (pending b) := by
    rw [setup,table,Five.Device.apply_map,unlabel]
    cases b <;> rfl
  rw [e] at g
  rw [Slot,align,Three.Cards.run_after,after_after]
  exact g

theorem startup (a : Phase) (b : Bool) (q : State) {t : Nat} (u : t<663) :
    ¬(alarm q).fires (run (launch a b) t) := by
  have g := (loaded a b).seen
  rw [←run_add] at g
  exact fun f => absurd ((g.window (by omega) (by omega)).mp f).1 (by omega)

theorem begins (a : Phase) (b : Bool) :
    (sim a).Rel (CTS.initial (source a) (word (pending b))) (run (launch a b) 663) :=
  (loaded a b).live

theorem launchCorrect (a : Phase) (b : Bool) :
    Halts CTS.next CTS.halted (CTS.initial (source a) (word (pending b))) ↔
      emptyAlarm.eventually ((launchCode a).row [b]) := by
  rw [launchRow,(sim a).correct (begins a b)]
  constructor
  · rintro ⟨n,h⟩
    exact ⟨663+n,by rwa [run_add]⟩
  rintro ⟨n,h⟩
  by_cases e : n<663
  · exact absurd h (startup _ _ _ e)
  exact ⟨n-663,by rwa [←run_add,show 663+(n-663)=n by omega]⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay
