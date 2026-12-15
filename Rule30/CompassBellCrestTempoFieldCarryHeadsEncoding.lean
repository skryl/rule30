import Rule30.CompassBellCrestTempoFieldCarryHeadsSimulation

/-! The compiler on literal tapes takes offset four of each data
block. The second copy of the data serves only to align the source
and supplies no new information to the installer. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Heads
open Pulse (Word)
open Phase (parity)

def extract : Nat → Word → Word
  | 0,_ => []
  | n+1,w => w[4]?.getD false::extract n (w.drop 32)
def decode (w : Word) := extract (w.length/64) w
def configure : Compiler := fun tape => Phase.installer (prep (decode tape))
def encoding := code configure

theorem take (w v : Word) : extract w.length (w.flatMap data++v)=w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [List.length_cons,List.flatMap_cons,List.append_assoc,extract]
    have a : (data b).length=32 := by cases b <;> decide
    rw [List.getElem?_append_left (by omega),←a,List.drop_left,ih]
    rfl

theorem decoded (w : Word) : decode (input w)=w := by
  rw [decode,(lengths w).1,first,show (64*w.length+32)/64=w.length by omega,input,take]

theorem literal (w : Word) : encoding.row (input w)=seed w := by
  rw [encoding,encoded,seed,Phase.seed,encoded]
  unfold configure
  rw [decoded]

theorem extent (w : Word) :
    (encoding.data (input w)).length=151+15637*(count w) := by
  rw [encoding,width,configure,decoded]
  rfl

theorem begins (w : Word) :
    sim.Rel (CTS.initial program (input w)) (encoding.row (input w)) := by
  rw [literal]
  exact init w

theorem detects (w : Word) :
    Prefix.alarm.eventually (encoding.row (input w)) ↔
    Halts CTS.next target.marked (CTS.initial program (input w)) :=
  (sim.correct (begins w)).symm

theorem oscillator (w : Word) (i : Nat) :
    Column.Heartbeat.breaks (encoding.row (input w)) i ↔
    Halts CTS.next target.marked (CTS.initial program (input w)) ∧
      i=314+30580*count w := by
  rw [literal,alarm]
  rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Heads
