import Rule30.BobbinLogicTailMirrorCarryDrive

/-! Read the low digit directly into the next write phase. The data
can then determine how the source treats a further independent word.
No clock or stored second copy of the low digit is needed. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Carry.Gate
open Drift (Sends flat convert realizes)
open HiddenTile.Ivy.Fifo (line)
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000

inductive Kind
  | clear
  | set
  | zero
  | start
deriving DecidableEq, Repr

def clock : Kind → Tape
  | .clear => [0,1,0]
  | .set => [4,0,0]
  | .zero => [0,4,1,4,4]
  | .start => [0,4,2,1,3,4,4,4,3,0,1,4,4,4,4,4,4,4,4,3,3,1]

def stem : Kind → Tape
  | .clear => [0,1]
  | .set => [4,0]
  | .zero => [0,4,1,0]
  | .start => [0,4,2,1,4,4,4,4,3,0,2,4,4,4,4,4,4,4,4,3,3]

def cursor : Kind → Bool → Digit
  | .clear,b => if b then 0 else 1
  | .set,b => if b then 1 else 0
  | .zero,b => if b then 0 else 4
  | .start,b => if b then 4 else 1

def last : Kind → Bool → Tape
  | .clear,b => if b then [2] else []
  | .set,b => if b then [1] else [0]
  | .zero,b => if b then [0] else []
  | .start,b => if b then [1,4] else [1]

theorem width (g : Kind) : (clock g).length=(stem g).length+1 := by cases g <;> rfl

theorem retain (g : Kind) : Sends (clock g) [1] (clock g) [1] := by
  apply Reel.sound
  cases g <;> decide +kernel

theorem drive (g : Kind) (b : Bool) :
    Sends (clock g) (marker b) (stem g++[cursor g b]) (last g b) := by
  apply Reel.sound
  cases g <;> cases b <;> decide +kernel

def prior (i : Nat) (g : Kind) := flat i++stem g
def lead (i : Nat) (g : Kind) := convert (4::prior i g) (flat i++clock g) []
def suffix (i : Nat) (g : Kind) (v : Tape) := convert (prior i g) (prior i g) v

def start (r : Bank) (t : List Op) (g : Kind) (v : Tape) :=
  lead (elapsed t) g++board r t++suffix (elapsed t) g v

def word (r : Bank) (t : List Op) (g : Kind) (v : Tape) :=
  Energy.literal 4 (start r t g v)

def result (r : Bank) (g : Kind) (v : Tape) :=
  pre (ones r.units++last g r.low) (send (cursor g r.low) v)

theorem deliver {i : Nat} {u : Tape} {r : Bank}
    (h : Sends (flat i) u (flat i) r.data) (g : Kind) (v : Tape) :
    turns ⟨4,lead i g++u++suffix i g v⟩ (i+(clock g).length)=result r g v := by
  have a : Sends (4::prior i g) (lead i g) (flat i++clock g) [] :=
    realizes _ _ _ (by simp [prior,width,Nat.add_assoc])
  have b := h.thenRun ((keep (retain g) r.units).join (drive g r.low))
  rw [←List.append_assoc,←prior] at b
  have c : Sends (prior i g) (suffix i g v) (prior i g) v := realizes _ _ _ rfl
  have d : Sends [cursor g r.low] v [(send (cursor g r.low) v).write]
      (send (cursor g r.low) v).ones := Sends.row rfl
  have e := (a.join b).join (c.thenRun d)
  have f := Scale.closes (p:=4) (q:=(send (cursor g r.low) v).write)
    (a:=lead i g++u++suffix i g v) (i:=4::prior i g) (by rw [e.1];rfl)
  rw [e.2,show (4::prior i g).length=i+(clock g).length from
    by simp [prior,flat,width,Nat.add_assoc]] at f
  exact f

theorem run (r : Bank) (t : List Op) (g : Kind) (v : Tape) :
    turns (scan 0 (word r t g v)) (elapsed t+(clock g).length)=result (execute r t) g v := by
  rw [word,Energy.install]
  exact deliver (complete r t) g v

theorem halt (r : Bank) (t : List Op) (g : Kind) (v : Tape) :
    (∃i,line source (word r t g v) i=[]) ↔ drains (result (execute r t) g v) := by
  rw [Fifo.halt,Depth.drop _ (elapsed t+(clock g).length),run]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Carry.Gate
