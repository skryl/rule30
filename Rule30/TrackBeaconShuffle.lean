import Rule30.TrackBeaconPeriodic

/-! A fixed Script program permits an arbitrary interleaving of both
counter alphabets and neutral slots. The two banks below use the same
order. The standard compiler is the special sorted case. -/
namespace Rule30.TrackBeacon.Shuffle
open DoubleRelay.Bobbin Script.Deck
open Residue.Deck (Done)
set_option Elab.async false

abbrev Slot := Option Bool
abbrev Slots := List Slot

def left (u : Slots) := u.count (some true)
def right (u : Slots) := u.count (some false)

structure Valid (u : Slots) (x y : Nat) : Prop where
  X : left u+1=2^x
  Y : right u+1=2^y

def sorted (x y : Nat) : Slots :=
  List.replicate (2^x-1) (some true) ++ List.replicate (2^y-1) (some false)

theorem legal (x y : Nat) : Valid (sorted x y) x y := by
  constructor <;> simp [sorted,left,right,List.count_replicate,Nat.sub_add_cancel (Nat.two_pow_pos _)]

def axis : Slot → Option Script.Axis
  | none => none
  | some true => some .X
  | some false => some .Y

def letter (a : Slot) := Item.reg (axis a)
def registers (u : Slots) := letter (some true)::(u.map letter++[letter (some false)])

theorem count (u : Slots) (a : Script.Axis) :
    marks (some a) (u.map letter) =
      match a with
      | .X => left u
      | .Y => right u
      | .Z => 0 := by
  induction u with
  | nil => cases a <;> rfl
  | cons b u ih =>
    rw [List.map_cons,marks_cons,ih]
    cases b with
    | none => cases a <;> simp [letter,axis,hit,left,right,List.count_cons]
    | some b => cases a <;> cases b <;> simp [letter,axis,hit,left,right,List.count_cons]

variable {u : Slots} {x y : Nat}

theorem bankCount (g : Valid u x y) (a : Script.Axis) :
    marks (some a) (registers u)=
      match a with
      | .X => 2^x
      | .Y => 2^y
      | .Z => 0 := by
  rw [registers,marks_cons,marks_append,count,marks_cons]
  cases a <;> simp [marks,hit,letter,axis,g.X,g.Y]

theorem skip (b : Bool) (bits : Word) (u : Slots) (z : Nat) :
    Tape b (registers u++digits .Z z++slots b bits) bits bits := by
  have h (v : Slots) : Tape b (v.map letter++(letter (some false)::digits .Z z++slots b bits))
      bits bits := by
    induction v with
    | nil => exact .reg _ ((tape_slots b bits).add _ _)
    | cons d v ih => exact .reg _ ih
  rw [registers,List.cons_append,List.cons_append,List.append_assoc,List.append_assoc,
    List.cons_append,List.nil_append]
  exact .reg _ (h u)

variable {m : Nat} (p : Script.Table m) (i : Fin m)

def contents (b : Bool) (u : Slots) :=
  registers u ++ digits .Z i.val ++ slots b (Track.Script.encode (Script.tape p))

def cells (u : Slots) :=
  load Script.PC.seek (contents p i false u) (contents p i true u)

theorem represent (g : Valid u x y) (b : Bool) :
    Fit (Script.tape p) (Script.initial p ⟨i,x,y⟩) 0 b (contents p i b u) := by
  constructor
  · intro d
    rw [contents,marks_append,marks_append,bankCount g,marks_digits,marks_slots]
    cases d <;> simp [Script.value,Script.initial]
  exact skip b _ _ _

theorem loaded (g : Valid u x y) :
    Holds (Script.tape p) (Script.initial p ⟨i,x,y⟩) (cells p i u) :=
  ⟨0,_,_,represent p i g false,represent p i g true,rfl⟩

def command (u : Slots) := Script.alphabet.input Script.machine (cells p i u)
def raw (u : Slots) := Weave.input (command p i u)

def Stops (w : Word) := Halts CTS.next CTS.halted (CTS.initial Script.source w)

theorem source (g : Valid u x y) :
    Stops (raw p i u) ↔ Halts (Two.step p) (Two.stopped p) ⟨i,x,y⟩ := by
  obtain ⟨safe,r⟩ := simulation Script.program _ _ _ (loaded p i g)
  exact (Script.alphabet.correct Script.machine (nonempty Script.program) (occupied (loaded p i g))
    safe).trans (r.trans (Script.correct p _))

theorem approaches (g : Valid u x y) : Track.Approaches Script.payload (command p i u) :=
  Script.alphabet.approaches Script.machine (nonempty Script.program) (occupied (loaded p i g))
    (simulation Script.program _ _ _ (loaded p i g)).1

end Rule30.TrackBeacon.Shuffle
