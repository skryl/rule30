import Rule30.BobbinLogicTailSwitchPair

/-! Two independent pairs. The first selection substitutes into both
highs of the second pair. The resulting length-one to length-three
words become the actual selector of the next 22 sweeps. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Switch.Nest
open Drift (Sends)
set_option Elab.async false
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

def start (b : Bool) : Tape :=
  if b then [2,0,0,0,1,1,0,1,1,1]
  else [4,0,2,2,4,4,0,0,0,2,2,0,4,4,2,4]

def enter (b : Bool) : Tape :=
  if b then [1,4,4,0,0,4,4,4,0,0,0,0,2,0,4,4,0,1,0,0,0,1,1,0,2,1,4,4,0,4,4,2,4,2,1,1,0,0,1,1]
  else [0,1,2,1,4,0,1,1,0,2,1,2,0,2,4,2,1,1,0,0,1,1,4,4,4,2,1,4,4,0,0,0,4,2,4,2,1,1,0,0,1,1]

def exit (b : Bool) : Tape :=
  if b then [1,1,1,0,1,1,4,4,2,4,4,2,0,2,1,0,0,0,1,1,2,2,1,1,0,1,2,2,0,1,4]
  else [1,1,1,0,1,1,4,4,2,4,4,2,0,1,0,2,4,4,4,2,2,0,1,4,2,4,4,4,4,0,0,1,2,0,1,1,1,4,4,4,4]

def stop (b : Bool) : Tape :=
  if b then [1,4,0,1,4,2,2,2,1,1,2,4]
  else [4,4,2,2,2,0,2,0,2,4]

def openingAt (b d : Bool) := start b ++ encode (change b (!d)) ++ enter b
def closingAt (b d : Bool) := exit b ++ encode (change b d) ++ stop b

theorem first (b d : Bool) : Sends beat (openingAt b d) (route d) [] := by
  refine reduce (by cases b <;> cases d <;> decide) (by decide) ?_
  apply Reel.sound
  cases b <;> cases d <;> decide +kernel

theorem last (b d : Bool) : Sends (route d) (closingAt b d) reset [] := by
  refine reduce (by cases b <;> cases d <;> decide) (by cases d <;> decide) ?_
  apply Reel.sound
  cases b <;> cases d <;> decide +kernel

abbrev Table := Bool → Bool → Tape

def inner (b d : Bool) (p q : Table) (w : Data) :=
  openingAt b d ++ pair (p b) ++ encode w ++ pair (q b) ++ closingAt b d

def place (d : Bool) (p q : Table) (w : Data) :=
  pair start ++ symbol (!d) ++ pair (fun b => enter b ++ pair (p b)) ++
  encode w ++ pair (fun b => pair (q b) ++ exit b) ++ symbol d ++ pair stop

theorem outside (b d : Bool) (p q : Table) (w : Data) :
    Sends beat (slot b (place d p q w)) reset (inner b d p q (transform b w)) := by
  have g := ((((((pair_ok b start).join (letter b (!d))).join
    (pair_ok b fun i => enter i ++ pair (p i))).join (data b w)).join
    (pair_ok b fun i => pair (q i) ++ exit i)).join (letter b d)).join (pair_ok b stop)
  simpa only [slot,place,inner,openingAt,closingAt,List.append_assoc] using issued g

theorem inside (b d : Bool) (p q : Table) (w : Data) :
    Sends beat (inner b d p q w) reset (p b d ++ encode (transform d w) ++ q b d) := by
  have g := ((((first b d).join (pair_ok d (p b))).join (data d w)).join
    (pair_ok d (q b))).join (last b d)
  simpa only [inner,List.nil_append,List.append_nil] using g

def guard (z : Tape) := Drift.convert reset finish z

theorem period {w y : Tape} (g : Sends beat w reset y) (z : Tape) :
    turns ⟨4,w++guard z⟩ 22 = ⟨4,y++z⟩ := by
  have h := g.join (Drift.realizes reset finish z (by rfl))
  have j := Scale.closes (i:=beat) (p:=4) (q:=4) (a:=w++guard z)
    (by rw [guard,h.1];rfl)
  rw [guard,h.2] at j
  exact j

def board (b d : Bool) (p q : Table) (w : Data) :=
  slot b (place d p q w) ++ guard (guard [])

theorem middle (b d : Bool) (p q : Table) (w : Data) :
    turns ⟨4,board b d p q w⟩ 22 = ⟨4,inner b d p q (transform b w) ++ guard []⟩ :=
  period (outside b d p q w) _

theorem both (b d : Bool) (p q : Table) (w : Data) :
    turns ⟨4,board b d p q w⟩ 44 =
      ⟨4,p b d ++ encode (transform d (transform b w)) ++ q b d⟩ := by
  rw [show 44=22+22 by rfl,turns.add,middle,period (inside _ _ _ _ _) [],List.append_nil]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Switch.Nest
