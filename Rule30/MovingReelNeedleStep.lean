import Rule30.MovingReelNeedle

/-!
A fixed local substitution followed by the even clock. In a test
the same raw token both participates in halving and advances the
clock that chooses the next label.
-/
namespace Rule30.MovingReel.Needle
open Spool (Frames select)
open Glyph

variable {Q : Type}

def slot (i j : Nat) (q r : Q) : Glyph Q → Frames (Glyph Q)
  | .x => List.replicate i (some x)
  | .y => List.replicate j (some y)
  | .label _ => [some (label q),some (label r)]

def spelling : Two.Instr Q → Glyph Q → Frames (Glyph Q)
  | .incX q => slot 4 2 q q
  | .incY q => slot 2 4 q q
  | .decX n z => slot 1 2 n z
  | .decY n z => slot 2 1 n z
  | .halt => fun _=>[]

def route (p : Q → Two.Instr Q) (w : List (Glyph Q)) :=
  match current w with
  | some q => w.flatMap (spelling (p q))
  | none => []

theorem copies {α β : Type} (f : α → List β) (a : α) (b : β) (k n : Nat)
    (h : f a=List.replicate k b) :
    (List.replicate n a).flatMap f=List.replicate (k*n) b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.flatMap_cons,h,ih,List.replicate_append_replicate,
      Nat.mul_succ,Nat.add_comm]

theorem blocks (s : Two.Config Q) (i j : Nat) (q r : Q) :
    (word s).flatMap (slot i j q r)=
      List.replicate (i*2^s.x) (some x) ++
        (List.replicate (j*2^s.y) (some y) ++ [some (label q),some (label r)]) := by
  rw [word,List.flatMap_append,List.flatMap_append,copies (slot i j q r) x (some x) i _ rfl,
    copies (slot i j q r) y (some y) j _ rfl,List.append_assoc]
  rfl

theorem jump (q r : Q) (b : Bool) :
    select b [some (label q),some (label r)]=[label (if b then r else q)] := by
  cases b <;> rfl

theorem counted (n : Nat) : 4*2^n=2*2^(n+1) := by rw [Nat.pow_succ];omega

theorem live (p : Q → Two.Instr Q) (s : Two.Config Q) (l : ¬Two.stopped p s) :
    select false (route p (word s))=word (Two.step p s) := by
  simp only [route,pointer,Two.step]
  unfold Two.stopped at l
  cases e : p s.pc with
  | halt => contradiction
  | incX q =>
    change select false ((word s).flatMap (slot 4 2 q q))=_
    rw [blocks,counted,even,even,jump]
    simp [word]
  | incY q =>
    change select false ((word s).flatMap (slot 2 4 q q))=_
    rw [blocks,counted,even,even,jump]
    simp [word]
  | decX n z =>
    change select false ((word s).flatMap (slot 1 2 n z))=_
    rw [blocks,Nat.one_mul,half,even,jump]
    by_cases d : s.x=0 <;> simp [word,d]
  | decY n z =>
    change select false ((word s).flatMap (slot 2 1 n z))=_
    rw [blocks,Nat.one_mul,even,half,jump]
    by_cases d : s.y=0 <;> simp [word,d]

theorem stop (p : Q → Two.Instr Q) (s : Two.Config Q) (l : Two.stopped p s) :
    route p (word s)=[] := by
  unfold Two.stopped at l
  simp [route,pointer,l,spelling]

theorem empty (p : Q → Two.Instr Q) (s : Two.Config Q) :
    select false (route p (word s))=[] ↔ Two.stopped p s := by
  by_cases d : Two.stopped p s
  · rw [stop p s d,select];simp [d]
  rw [live p s d]
  simp [word,d]

end Rule30.MovingReel.Needle
