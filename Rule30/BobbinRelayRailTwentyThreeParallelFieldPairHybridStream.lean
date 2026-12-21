import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairHybridOp

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Exact passive coding of an arbitrary stream of joint control and counter
instructions. All initial blocks are prepared independently.
-/

namespace Field.Pair.Hybrid
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Prime

variable {x y s : Tape} {n i k t r l m w j : Nat} {u v z a b : Trace} {p q : Bits}

def plain : Bool → Prime.Tile
  | false => 0
  | true => 1

theorem fields (w : List Bool) (s : Tape) :
    Prime.tape (w.map plain) s=prefixTape w s := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [List.map_cons,Prime.tape,prefixTape,ih]
    cases b <;> rfl

theorem lengths (w : List Bool) : Prime.span (w.map plain)=width w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [List.map_cons,Prime.span,width,ih]
    cases b <;> rfl

def plate (g : Gate) :=
  (trim g).word.map plain ++ (front ++ (middle g ++ rear))

theorem plate_eq (g : Gate) (s : Tape) : Prime.tape (plate g) s=stock g s := by
  rw [plate,Prime.tape_append,Prime.tape_append,Prime.tape_append,fields]
  rfl

theorem plate_size (g : Gate) : Prime.span (plate g)=10734 := by
  rw [plate,span_append,span_append,span_append,lengths,Meter.Key.footprint,widthMiddle]
  rfl

theorem script (w : List Gate) (s : Tape) :
    Prime.tape (w.flatMap plate) s=program w s := by
  induction w with
  | nil => rfl
  | cons g w ih => rw [List.flatMap_cons,Prime.tape_append,plate_eq,ih];rfl

theorem script_size (w : List Gate) : Prime.span (w.flatMap plate)=10734*w.length := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    rw [List.flatMap_cons,span_append,plate_size,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

def Op.tiles (a : Op) := a.key.word.map plain ++ (Pair.compile a.undo).flatMap plate

theorem Op.write (a : Op) (s : Tape) : Prime.tape a.tiles s=a.emit s := by
  rw [tiles,Prime.tape_append,fields,script]
  rfl

theorem Op.width (a : Op) : Prime.span a.tiles=87726 := by
  rw [tiles,span_append,lengths,Meter.Key.footprint,script_size,Pair.length]

abbrev Script := Nat → Op
def feed (f : Script) (j : Nat) : Tape := fun i =>
  Prime.tape (f (j+i/87726)).tiles empty (i%87726)

theorem peel (f : Script) (j : Nat) :
    feed f j=Prime.tape (f j).tiles (feed f (j+1)) := by
  funext r
  by_cases l : r<87726
  · rw [feed,Nat.div_eq_of_lt l,Nat.add_zero,Nat.mod_eq_of_lt l]
    exact Prime.early _ _ _ _ (by rw [Op.width];exact l)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 87726≤r)
  have g := congrFun (Prime.tail (f j).tiles (feed f (j+1))) i
  rw [Op.width,drop] at g
  rw [g,feed,feed,show j+(87726+i)/87726=j+1+i/87726 by omega,
    show (87726+i)%87726=i%87726 by omega]

theorem packed (f : Script) (j : Nat) :
    feed f j=(f j).emit (feed f (j+1)) := by rw [peel f j,Op.write]

theorem stable (f : Script) (j : Nat) : Stable (feed f j) := by
  unfold Stable
  funext i
  induction i using Nat.strongRecOn generalizing j with
  | ind i ih =>
    have g := ((f j).panel (false,false)).shift
      (Repeat.unscan history (feed f (j+1))) 1
    rw [show stack 1=history by rfl,Repeat.packed] at g
    have e := Repeat.unpacked history ((f j).emit (Repeat.unscan history (feed f (j+1))))
    rw [g] at e
    rw [packed f j,e,←Op.write,←Op.write]
    by_cases h : i<87726
    · exact Prime.early _ _ _ _ (by rw [Op.width];exact h)
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 87726≤i)
    change drop (Prime.tape _ _) 87726 r=drop (Prime.tape _ _) 87726 r
    rw [←(f j).width,Prime.tail,Prime.tail]
    exact ih _ (by omega) _

theorem ready (f : Script) (j : Nat) :
    feed f j=(f j).pack (feed f (j+1)) := by
  rw [Op.install _ (stable _ _),←packed]

end Field.Pair.Hybrid

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
