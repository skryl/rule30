import Rule30.PacketTarget

/-!
Any finite number of stored targets with independent Boolean inputs.
The low output of each stage enters the next one. After the finite
list the ordinary 228-digit program continues indefinitely.
-/
namespace Rule30.Diagonal.Packets
open Sections
open GrowingWord (append three two)

abbrev Records := List (Bool × Bool)

def queue (w : Stream) : Records → Tape
  | [] => stream w
  | (b,d)::xs => append (command (nandCode b)) (preload d (queue w xs))

def fold : Records → Bool → Bool
  | [],x => x
  | (b,d)::xs,x => fold xs (result x b d)

def beginTape (x : Bool) (xs : Records) (w : Stream) :=
  append [two,three] (updateTail x (queue w xs))

def installRow (x : Bool) (xs : Records) (w : Stream) :=
  realize (beginTape x xs w)

structure Point (u : Tape) (n : Nat) (x : Bool) (xs : Records) (w : Stream) : Prop where
  active : Active u n
  tail : drop u n = updateTail x (queue w xs)

variable {u : Tape} {n : Nat} {x b d : Bool} {xs : Records} {w : Stream}

theorem Point.initial (x : Bool) (xs : Records) (w : Stream) :
    Point (beginTape x xs w) 2 x xs w := by
  have e : Guarded [two,three] := by unfold Guarded;decide
  exact ⟨(guarded _ _).mp e,funext (GrowingWord.beyond _ _)⟩

theorem Point.stage (h : Point u n x ((b,d)::xs) w) : Stage u n x b d (queue w xs) := by
  have a := h.tail
  rw [queue,altered] at a
  exact ⟨h.active,a⟩

theorem Point.step (h : Point u n x ((b,d)::xs) w) :
    Point (powers u 89) (n+241) (result x b d) xs w :=
  ⟨h.stage.exit.1,h.stage.exit.2⟩

theorem Point.follow (ys : Records) (h : Point u n x (ys++xs) w) :
    Point (powers u (89*ys.length)) (n+241*ys.length) (fold ys x) xs w := by
  induction ys generalizing u n x with
  | nil => simpa [powers,fold]
  | cons y ys ih =>
    rcases y with ⟨b,d⟩
    rw [List.length_cons,Nat.mul_succ,Nat.mul_succ,fold,
      show 89*ys.length+89=89+89*ys.length by omega,Sweep.powers_add,
      show n+(241*ys.length+241)=n+241+241*ys.length by omega]
    exact ih h.step

theorem Point.exit (h : Point u n x [] w) : Frame u n x w :=
  ⟨h.active,h.tail.trans (headed w x)⟩

theorem installed (x : Bool) (xs : Records) (w : Stream) :
    Blank (installRow x xs w) ∧ Point (pairAt (installRow x xs w) 0) 2 x xs w := by
  rw [installRow,realize_all]
  exact ⟨realized_blank _,Point.initial _ _ _⟩

theorem stageAt (x : Bool) (before after : Records) (b d : Bool) (w : Stream) :
    Stage (pairAt (installRow x (before++(b,d)::after) w) (89*before.length))
      (2+241*before.length) (fold before x) b d (queue w after) := by
  have a := installed x (before++(b,d)::after) w
  have e := (Point.follow before a.2).stage
  rw [← Sweep.orbit a.1,Nat.zero_add] at e
  exact e

theorem finish (x : Bool) (xs : Records) (w : Stream) :
    Frame (pairAt (installRow x xs w) (89*xs.length)) (2+241*xs.length) (fold xs x) w := by
  have a := installed x xs w
  have h : Point (pairAt (installRow x xs w) 0) 2 x (xs++[]) w := by
    rw [List.append_nil];exact a.2
  have e := (Point.follow xs h).exit
  rw [← Sweep.orbit a.1,Nat.zero_add] at e
  exact e

theorem forever (x : Bool) (xs : Records) (w : Stream) (k : Nat) :
    Frame (pairAt (installRow x xs w) (89*xs.length+84*k))
      (2+241*xs.length+228*k) (track w (fold xs x) k) (shift w k) := by
  rw [Sweep.orbit (installed _ _ _).1]
  exact (finish _ _ _).forever k

end Rule30.Diagonal.Packets
