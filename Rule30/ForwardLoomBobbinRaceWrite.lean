import Rule30.ForwardLoomBobbinRaceGate
import Rule30.ForwardLoomBobbinCompare

/-! Store an ordered family of independent results and release a
chosen comparison after any wait. The last generated 3 controls the
write position of a separate suffix. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Circuit.Race
open HiddenTile.Ivy.Fifo (Word line)

/-- A fixed per-digit substitution with four X records and one
trailing zero added only to the complete word. -/
def mark (r : Digit) : Word :=
  let d := (r.val+3)%5
  List.replicate d false ++ true::List.replicate (5-d) false

def pack (u : Tape) := load (u.flatMap mark ++ Depth.tail)

theorem installed (u : Tape) : turns (scan 0 (pack u)) 2=⟨0,u⟩ := by
  rw [pack,transduction]
  induction u with
  | nil => rfl
  | cons r u ih =>
    have a : ∀d : Digit,count 1 (mark d)=⟨1,[d]⟩ := by decide
    rw [List.flatMap_cons,List.append_assoc,count.append,a,ih]
    rfl

theorem recorded {u v : Tape} {n : Nat} (h : Runs n u v) :
    read (pack u) (stamp (pack u) (2+n))=⟨0,v⟩ := by
  rw [exact,turns.add,installed,h.done]

theorem finished (i j : Nat) :
    (∃t,line source (pack (race i j)) t=[]) ↔ j<i := by
  let n := 2*max i j+4
  have a : Runs n (race i j) (flag (decide (i≤j))) := arbitrary i j _ (by omega) (by omega)
  rw [halt,Depth.drop _ 2,installed,Depth.drop _ n,a.done]
  by_cases h : i≤j
  · rw [flag,if_pos (by simpa using h)]
    refine iff_of_false ?_ (by omega)
    rintro ⟨m,e⟩
    rw [(hold m).done] at e
    contradiction
  rw [flag,if_neg (by simpa using h)]
  exact iff_of_true ⟨0,rfl⟩ (by omega)

def flame (b : Bool) : Tape := if b then [4,4,4,4,4] else []
def pairs (b : Bool) : Tape := if b then [2,3,2,3,2,3,2,3,2,3] else []
def active (b : Bool) : Tape := if b then [1,2,3,4,0] else []
def rest (b : Bool) : Tape := if b then [2,1,3,4,1] else []
def position (b : Bool) : Digit := if b then 1 else 0

theorem fireFlag {u : Tape} {n : Nat} {b : Bool} (h : Runs n u (flag b)) :
    Runs (n+2) (guard 4 n u) (pairs b) := by
  have a : send 4 (flag b)=⟨4,flame b⟩ := by cases b <;> rfl
  exact (release h a).chain (Runs.step (by cases b <;> rfl))

theorem firePairs (b : Bool) : send 0 (pairs b)=⟨0,active b⟩ := by cases b <;> rfl

theorem fireActive (b : Bool) :
    send 0 (active b)=⟨position b,rest b⟩ := by cases b <;> rfl

/-- No external reader advances or routes the suffix. -/
def writer (n : Nat) (u v : Tape) := guard 4 n u ++ lift (n+3) v

theorem produce {u : Tape} {n : Nat} {b : Bool} (h : Runs n u (flag b)) (v : Tape) :
    Runs (n+2) (writer n u v) (pairs b++lift 1 v) := by
  rw [writer,show n+3=n+2+1 by omega,split (n+2) 1]
  exact (fireFlag h).append (delayed _ _)

theorem activated {u : Tape} {n : Nat} {b : Bool} (h : Runs n u (flag b)) (v : Tape) :
    Runs (n+3) (writer n u v) (active b++v) :=
  ((fireFlag h).chain (Runs.step (firePairs b))).append (delayed _ _)

theorem conditional {u : Tape} {n : Nat} {b : Bool} (h : Runs n u (flag b)) (v : Tape) :
    turns ⟨0,writer n u v⟩ (n+4)=pre (rest b) (send (position b) v) := by
  rw [turns,(activated h v).done,turn,send.append,fireActive]

theorem compareWrite (i j n : Nat) (a : 2*i+3≤n) (b : 2*j+4≤n) (v : Tape) :
    read (pack (writer n (race i j) v)) (stamp (pack (writer n (race i j) v)) (2+(n+4)))=
      pre (rest (decide (i≤j))) (send (position (decide (i≤j))) v) := by
  rw [exact,turns.add,installed,conditional (compare _ _ _ a b)]

end Rule30.ForwardLoom.Bobbin.Fifo.Circuit.Race
