import Rule30.Quad.GliderThresholdWord
import Rule30.Quad.GliderTallyReply

/-! A table of four-bit records after a signed address computation.
The first two bits set a local delay and the next two receive an
addressed write. Each record has zero net effect on the timing. -/
namespace Rule30.Quad.Glider.Fetch
open Branch (Block)
open Lamp.Block (total plus many)
open Threshold (pause)
open List (replicate)

structure Record where
  a : Bool
  b : Bool
  c : Bool
  d : Bool

abbrev Memory := Nat → Record

def Record.control (r : Record) := Tally.answer r.a r.b
def Record.value (r : Record) := r.c && (r.d ^^ (!r.control))

def task (r : Record) : Block :=
  [.sense r.a r.b, .test r.c r.d,.sense (!r.a) r.b,.sense (!r.b) false,.dec]

def page (r : Record) : Block := replicate 23 pause ++ task r ++ replicate 18 pause

def bank (m : Memory) : Nat → Block
  | 0 => []
  | n+1 => page (m n) ++ bank m n

def extend (w : Block) : Block := w.flatMap (fun o => replicate 1184 o)

def start (w : Block) : Block :=
  extend w ++ replicate 594 .dec ++ replicate (11*w.length+6) pause

def code (w : Block) (m : Memory) := start w ++ bank m (w.length+1)
def input (w : Block) (m : Memory) := Threshold.seed (code w m)
def width (n : Nat) := 1241*n+646
def slot (n e : Nat) := width n-46*e-23
def arrival (n d : Nat) := Threshold.time (width n)-116196-232208*d

theorem task_zero (r : Record) : total (task r)=0 := by
  rcases r with ⟨a,b,c,d⟩
  cases a <;> cases b <;> decide +revert

theorem page_zero (r : Record) : total (page r)=0 := by
  rw [page,plus,plus,many,task_zero,many]
  simp [pause,Tally.Op.change]

theorem bank_size (m : Memory) (n : Nat) : (bank m n).length=46*n ∧ total (bank m n)=0 := by
  induction n with
  | zero => simp [bank,total,Tally.count]
  | succ n ih =>
    rw [bank,List.length_append,plus,page_zero,ih.1,ih.2,show (page (m n)).length=46 by rfl]
    exact ⟨by omega,by omega⟩

theorem bank_split (m : Memory) (n e : Nat) (h : e<n) :
    ∃ u : Block,bank m n=u++page (m e)++bank m e ∧ u.length=46*(n-e-1) ∧ total u=0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases last : e=n
    · subst e
      exact ⟨[],by rw [bank,List.nil_append],by simp;omega,by simp [total,Tally.count]⟩
    obtain ⟨u,a,b,c⟩ := ih (by omega)
    refine ⟨page (m n)++u,by rw [bank,a];simp only [List.append_assoc],?_,?_⟩
    · rw [List.length_append,b,show (page (m n)).length=46 by rfl];omega
    rw [plus,page_zero,c,Int.add_zero]

theorem extend_add (u v : Block) : extend (u++v)=extend u++extend v := by
  simp only [extend,List.flatMap_append]

theorem copies (w : Block) : (extend w).length=1184*w.length ∧ total (extend w)=1184*total w := by
  induction w with
  | nil => exact ⟨rfl,by change (0:Int)=1184*0;decide⟩
  | cons o w ih =>
    rw [←List.singleton_append,extend_add,
      show extend [o]=replicate 1184 o by simp only [extend,List.flatMap_cons,List.flatMap_nil,List.append_nil],
      List.length_append,List.length_replicate,List.length_append,ih.1,plus,many,ih.2,
      plus,Threshold.firstOp]
    simp only [List.length_cons,List.length_nil]
    constructor <;> omega

theorem initial (w : Block) :
    (start w).length=1195*w.length+600 ∧ total (start w)=1184*total w-594 := by
  unfold start
  simp only [List.length_append,List.length_replicate,plus,many,(copies w).1,(copies w).2,
    pause,Tally.Op.change]
  constructor <;> omega

theorem totals (w : Block) (m : Memory) :
    (code w m).length=width w.length ∧ total (code w m)=1184*total w-594 := by
  rw [code,List.length_append,plus,(initial w).1,(initial w).2,
    (bank_size _ _).1,(bank_size _ _).2]
  unfold width
  constructor <;> omega

theorem exteriors (w : Block) (m : Memory) (k : Int) :
    (k≤Threshold.low (width w.length) → input w m k=Lamp.left k) ∧
    (Threshold.source (width w.length)+38≤k → input w m k=false) := by
  rw [←(totals w m).1]
  exact Threshold.exteriors (code w m) (73*w.length+38) (by rw [(totals w m).1];unfold width;omega) k

end Rule30.Quad.Glider.Fetch
