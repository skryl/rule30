import Rule30.LampStopPlateTap

/-! Each selected bit is compiled independently. Its variable-length
record is read in order and again with the running selection phase.
The number of scheduled slots is the same in the two observations. -/
namespace Rule30.LampStop.Plate
open Packet TritLatch DoubleRelay.Bobbin
open HiddenTile.Ivy.Fifo (Word)
open Shuttle.Switch (Live)
set_option Elab.async false
set_option maxHeartbeats 2600000

def pair (x : Row) (m : Nat) (i thin : Bool) :=
  read x m i false thin ++ read (run x 432) (m-2) i true thin

def band (x : Row) (m : Nat) (i thin : Bool) : Nat → Word
  | 0 => []
  | n+1 => pair x m i thin ++ band (run x 864) (m-4) (!i) thin n

def material (P w : Word) (q thin : Bool) :=
  if thin then ((Track.machine P).walk false q w).2 else w

variable {x : Row} {s : Fin 3} {u : Commands} {i b : Bool} {d : Option Bool}
variable {n : Nat} {w P : Word}

theorem mark (h : Live x s (twice b++u)) (i value thin : Bool) :
    read x (2+u.length) i value thin=
      if b && valid s i thin then Weave.letter value else [] := by
  have q := report (u:=enable b::u) (a:=b) h i value thin
  rw [List.length_cons,show u.length+1+1=2+u.length by omega] at q
  exact q

theorem readPair (h : Live x s (card d++u)) (i thin : Bool) :
    pair x (4+u.length) i thin =
      if valid s i thin then Weave.input d.toList else [] := by
  rw [card,List.append_assoc] at h
  have q := mark h i false thin
  rw [List.length_append,twiceSize,←Nat.add_assoc] at q
  have k := h.skip
  rw [twiceSize,twiceActs] at k
  have r := mark k i true thin
  rw [pair,show 4+u.length-2=2+u.length by omega,q,show 432=216*2 by decide,r]
  cases d with
  | none => cases valid s i thin <;> rfl
  | some b => cases b <;> cases valid s i thin <;> rfl

theorem written (P : Word) (s : Fin 3) (w : Word) (i thin : Bool) :
    (if valid s i thin then Weave.input w.head?.toList else []) ++
      Weave.input (material P w.tail (high (!i) s) thin)=
      Weave.input (material P w (high i s) thin) := by
  have e : high (!i) s=(!high i s) := by
    by_cases h : s=2 <;> simp [high,h]
  rw [e]
  cases w with
  | nil => cases thin <;> cases high i s <;> simp [material,Weave.input,Weave.Machine.walk]
  | cons b w =>
    unfold valid
    cases b <;> cases thin <;> cases high i s <;> rfl

theorem record (h : Live x s (pack w n++u)) (l : w.length≤n)
    (P : Word) (i thin : Bool) :
    band x (4*n+u.length) i thin n=Weave.input (material P w (high i s) thin) := by
  induction n generalizing w x i with
  | zero =>
    have d := List.eq_nil_of_length_eq_zero (by omega : w.length=0)
    subst w;cases thin <;> rfl
  | succ n ih =>
    rw [pack,List.append_assoc] at h
    have q := readPair h i thin
    rw [List.length_append,packSize] at q
    have k := h.skip
    rw [cardSize,cardActs] at k
    rw [band,show 4*(n+1)+u.length=4+(4*n+u.length) by omega,Nat.add_sub_cancel_left,q,
      show 864=216*4 by decide,ih k (by rw [List.length_tail];omega),written]

theorem enough (P : Word) (b : Bool) : (Track.emit P b).length≤capacity P := by
  cases b <;> simp [Track.emit,capacity]

theorem roomFor (h : Live x s (block P i b++u)) :
    Live (run x 432) (label i s)
      (pack (Track.emit P b) (capacity P) ++ ((paint (!i) ++ select i b)++u)) := by
  rw [block,List.append_assoc,List.append_assoc] at h
  have q := h.skip
  rw [paintSize] at q
  exact q

theorem readBlock (h : Live x s (block P i b++u)) (e : P.length%2=0) (thin : Bool) :
    band (run x 432) (pitch P+u.length-2) i thin (capacity P)=
      Weave.input (if thin then TrackSpool.Switch.piece P false (phase i s) b else Track.emit P b) := by
  have a := record (roomFor h) (enough P b) P i thin
  rw [List.length_append,List.length_append,paintSize,size,(color i s).1,
    show 4*capacity P+(2+5+u.length)=pitch P+u.length-2 by unfold pitch;omega,
    material,TrackSpool.Switch.single e] at a
  exact a

end Rule30.LampStop.Plate
