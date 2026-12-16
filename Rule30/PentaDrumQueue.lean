import Rule30.PentaDrumRestore

namespace Rule30.Penta.Drum
open Rule30.Two.Feedback
open Rule30.Two.Feedback.Five (Held Live packet load act eval)
open Five.Dwell (profile)
open HiddenTile.Ivy.Fifo (Word)
open Rail (Pair Frame Slot frame pair remove dual)
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {s t : Digit} {b c : Bool} {u v : Word}
variable {P : Tape} {L : List Slot}
open Cord (Ready runPlain record play plain symbol step tap)
variable {z : Slot} {p q : Pair}

abbrev Packet := Pair × Frame
abbrev Train := List Packet

/-- The first child alone inherits the marker. Every other mark is a
constant low pair. All child addresses are determined by the payload. -/
def tag (mark : Pair) : List Frame → Train
  | [] => []
  | w::ws => (mark,w) :: ws.map (dual false,·)

def loadSlots (c : Bool) (L : List Slot) : Train := tag (dual c) (L.map Rail.frame)

theorem low (L : List Slot) :
    loadSlots false L=(L.map Rail.frame).map (dual false,·) := by cases L <;> rfl

theorem front (c : Bool) (z : Slot) (L : List Slot) :
    loadSlots c (z::L)=(dual c,Rail.frame z)::loadSlots false L := by rw [low];rfl

theorem join (c : Bool) (L K : List Slot) (l : L≠[]) :
    loadSlots c (L++K)=loadSlots c L ++ loadSlots false K := by
  cases L with
  | nil => contradiction
  | cons z L =>
    rw [List.cons_append,front,front,low,low,low,List.cons_append,List.map_append,List.map_append]

structure Board where
  raw : Row
  old : Pair
  queue : Train

def beginAt (x : Row) (b c : Bool) (L : List Slot) (U : Train) : Board :=
  ⟨x,dual b,loadSlots c L ++ U⟩

def hit (P : Tape) (q : Board) (p : Packet) (rest : Train) : Board × Bool :=
  let ((x,old),alarm,mark) := check q.raw q.old p.1 p.2
  let w := Rail.layout P p.2
  let children := Cord.extract P (record x w)
  (⟨runBits x w,old,rest ++ tag mark children⟩,alarm.1)


def visit (P : Tape) (q : Board) : Board × Bool :=
  match q.queue with
  | [] => (q,false)
  | p::u => hit P q p u

def walk (P : Tape) : Nat → Board → Board
  | 0,q => q
  | n+1,q => walk P n (visit P q).1

def pulse (P : Tape) (q : Board) (n : Nat) := (visit P (walk P n q)).2

theorem travel (P : Tape) (q : Board) (n m : Nat) :
    walk P (n+m) q=walk P m (walk P n q) := by
  induction n generalizing q with
  | zero => rw [Nat.zero_add];rfl
  | succ n ih => rw [Nat.succ_add,walk,walk,ih]

theorem shift (P : Tape) (q : Board) (n m : Nat) :
    pulse P q (n+m)=pulse P (walk P n q) m := by rw [pulse,travel];rfl


end Rule30.Penta.Drum
