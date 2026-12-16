import Rule30.MovingReelReflexAlarm

/-!
Two X tests. Each token expands independently. Only the label
looks up the exits of the two possible second instructions. Their
four alternatives are interleaved.
-/
namespace Rule30.MovingReel.Reflex
open Needle (Glyph word)
open Spool (Frames select)

variable {α Q : Type}

def exits (p : Q → Two.Instr Q) (q : Q) : Q × Q :=
  match p q with
  | .decX a b => (a,b)
  | _ => (q,q)

def expand (p : Q → Two.Instr Q) : Glyph Q → Frames (Glyph Q)
  | .x => [some .x]
  | .y => List.replicate 4 (some .y)
  | .label q =>
    let (n,z) := exits p q
    let (a,b) := exits p n
    let (c,d) := exits p z
    [some (.label a),some (.label c),some (.label b),some (.label d)]

structure Fork (p : Q → Two.Instr Q) (q n z a b c d : Q) : Prop where
  entry : p q=.decX n z
  high : p n=.decX a b
  low : p z=.decX c d

theorem nested (v : Frames α) (u : Bool) : thin u v=select u (v.map some) := by
  induction v generalizing u with
  | nil => rfl
  | cons g v ih =>
    rw [thin,ih,List.map_cons,select]
    cases u <;> rfl

theorem half (g : α) (n : Nat) (w : Frames α) :
    thin false (List.replicate (2^n) (some g)++w)=
      List.replicate (2^(n-1)) (some g)++thin (decide (n=0)) w := by
  rw [nested,List.map_append,List.map_replicate,Needle.half,←nested]

theorem quarter (g : α) (n : Nat) (w : Frames α) (u : Bool) :
    thin u (List.replicate (4*n) (some g)++w)=List.replicate (2*n) (some g)++thin u w := by
  rw [nested,List.map_append,List.map_replicate,show 4*n=2*(2*n) by omega,Needle.even,←nested]

variable {p : Q → Two.Instr Q} {n z a b c d : Q} (s : Two.Config Q)
variable (e : Fork p s.pc n z a b c d)

include e

theorem rawFork :
    (word s).flatMap (expand p)=
      List.replicate (2^s.x) (some .x)++
      (List.replicate (4*2^s.y) (some .y)++
        [some (.label a),some (.label c),some (.label b),some (.label d)]) := by
  rw [word,List.flatMap_append,List.flatMap_append,
    Needle.copies (expand p) .x (some .x) 1 _ rfl,
    Needle.copies (expand p) .y (some .y) 4 _ rfl,Nat.one_mul,List.append_assoc]
  simp [expand,exits,e.entry,e.high,e.low]

theorem nextLive : ¬Two.stopped p (Two.step p s) := by
  by_cases h : s.x=0 <;> simp [Two.step,Two.stopped,e.entry,h,e.high,e.low]

theorem handoff :
    thin false ((word s).flatMap (expand p))=Needle.route p (word (Two.step p s)) := by
  rw [rawFork s e,half,quarter,Needle.route,Needle.pointer]
  by_cases h : s.x=0
  · simp only [Two.step,e.entry,h,if_true,e.low,Needle.spelling,Needle.blocks]
    simp [thin]
  simp only [Two.step,e.entry,h,if_false,e.high,Needle.spelling,Needle.blocks]
  simp [thin]

theorem result :
    select false (thin false ((word s).flatMap (expand p)))=word (Two.step p (Two.step p s)) := by
  rw [handoff s e,Needle.live p _ (nextLive s e)]

end Rule30.MovingReel.Reflex
