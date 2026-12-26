import Rule30.BobbinLogicTailTrioLatch

/-! A stored low digit selects the next program, even when both
histories reach the same arithmetic operand before the read. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Trio.Hold.Latch
open HiddenTile.Ivy.Fifo (Word)
open Drift (Sends)
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def toward : Tape :=
  [3,3,3,3,3,3,1,0,2,3,3,4,1,2,2,2,2,1,1,4,3,1,0,0,3,0,0,0,0,3,4,3,1,1,4,3,3,2,2]

def away : Tape :=
  [2,2,0,0,2,2,2,0,0,4,2,3,1,1,1,0,3,4,3,4,0,3,3,3,0,0,0,1,1,0,0,1,1,2,2,2,1,1,1,0,0,3,3,1,1,0,0,3,3,2,2,2,3]

def wire (b : Bool) : Tape := [if b then 3 else 1,0,0,0,0,1,0]
def route (b : Bool) : Site := if b then 2 else 0

theorem bridge (b : Bool) :
    Sends (wire b) toward (pulse (route b)) [] ∧
    Sends (pulse (route b)) away (wire b) [] := by
  constructor <;> apply Reel.sound <;> decide +revert +kernel

def fromCell : Tape := [3,4,0,0,0,1,0] ++ rest 46
def toCell : Tape := [3,0,1,0,0,1,1] ++ rest 46

theorem openCell (b : Bool) :
    Sends fromCell (west b) (wire b ++ rest 46) [] ∧
    Sends (wire b ++ rest 46) (east b) toCell [] := by
  constructor <;> apply Reel.sound <;> decide +revert +kernel

def chooseArm (f : Bool → Tape) (i : Site) :=
  Drift.convert (rest 46) (rest 46) (f (decide (i=2)))

def choice (f : Bool → Tape) := toward ++ select (chooseArm f) ++ away

theorem decideBit (b : Bool) (f : Bool → Tape) :
    Sends fromCell (cell b (choice f)) toCell (f b) := by
  obtain ⟨x,y⟩ := bridge b
  have a := choose (route b) (chooseArm f)
  unfold chooseArm at a
  rw [show decide (route b=2) = b by cases b <;> decide] at a
  have m := a.thenRun (Drift.realizes _ _ _ rfl)
  obtain ⟨l,r⟩ := openCell b
  have d := (x.thenRun (Sends.empty _)).join m
  have j := (l.join (d.join (y.thenRun (Sends.empty _)))).join r
  rw [List.nil_append,List.append_nil,List.nil_append,List.append_nil] at j
  exact j

def beginRead := Drift.convert (mode true) fromCell []
def endRead := Drift.convert toCell (mode true) []

def swapIn (f : Bool → Tape) :=
  later 1 beginRead ++ wrapped true (load (choice f)) ++ later 1 endRead

theorem swapIn_ok (b : Bool) (f : Bool → Tape) :
    Sends (trace [b,true]) (swapIn f) (trace [b,true]) (f b) := by
  have e (w : Tape) : Sends (mode b) (later 1 w) (mode b) w := by
    have a := deliver 1 w [b] rfl
    rw [show trace [b]=mode b from List.append_nil _] at a
    exact a
  have g := ((e beginRead).join (advance b true (loaded b (choice f)))).join (e endRead)
  have x : Sends (mode true) beginRead fromCell [] := Drift.realizes _ _ _ rfl
  have y : Sends toCell endRead (mode true) [] := Drift.realizes _ _ _ rfl
  have h := (x.join (decideBit b f)).join y
  rw [List.nil_append,List.append_nil] at h
  rw [trace,List.flatMap_cons,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  exact g.thenRun h

/-- One template for both residues. -/
def launch (f : Bool → Tape) (x : Nat) :=
  Trio.tape ((program demo 0 2).load (swapIn f)) x

theorem dispatch (b : Bool) (j : Nat) (f : Bool → Tape) :
    let s := launch f (initial b j)
    read s (stamp s 200)=board (f b) (18*j+15) := by
  dsimp only
  rw [Fifo.exact,launch]
  have a (z : Tape) (m : Nat) : scan 0 (Trio.tape z m)=board z m := Energy.install _ _
  rw [a]
  exact works demo 0 2 (sameSecond b j) rfl (swapIn_ok b f)

/-- The program and its length may both depend on the stored bit. -/
def next (p : Bool → Program) (n : Bool → Nat) (u : Bool → Tape) (b : Bool) :=
  (program (p b) 0 (n b)).load (u b)

theorem resume (p : Bool → Program) (n : Bool → Nat) (u : Bool → Tape)
    (b : Bool) (j : Nat) {w : Word} {y : Nat} {v : Tape}
    (h : Steps (p b) 0 (18*j+15) w y) (l : w.length=n b)
    (g : Sends (trace w) (u b) (trace w) v) :
    let s := launch (next p n u) (initial b j)
    read s (stamp s (200+100*n b))=board v y := by
  dsimp only
  have e := dispatch b j (next p n u)
  dsimp only at e
  rw [Fifo.exact] at e
  rw [Fifo.exact,turns.add,e]
  exact works (p b) 0 (n b) h l g


def triple : Instruction :=
  ⟨fun i => if i=0 then ⟨⟨0,1,0⟩,3⟩ else table i, by decide +kernel, by decide +kernel⟩

def decision (b : Bool) : Program := fun _ => if b then triple else exampleOp

def template := next decision (fun _ => 1) (fun _ => [])

def out (b : Bool) (k : Nat) := if b then 54*k+21 else 36*k+13

/-- The third call sees 90*k+33 on both paths, and acts on digit 3
in both. Remembering the first digit selects a genuinely different
scale for this call. -/
theorem branched (b : Bool) (k : Nat) :
    let s := launch template (initial b (5*k+1))
    read s (stamp s 300)=board [] (out b k) := by
  have h : Steps (decision b) 0 (18*(5*k+1)+15) [false] (out b k) := by
    rw [show 18*(5*k+1)+15=5*(18*k+6)+3 by omega]
    cases b
    · rw [show out false k=2*(18*k+6)+1 by change 36*k+13=_;omega]
      exact .step (x:=18*k+6) (b:=false) .done
    · rw [show out true k=3*(18*k+6)+3 by change 54*k+21=_;omega]
      exact .step (x:=18*k+6) (b:=false) .done
  exact resume decision (fun _ => 1) (fun _ => []) b (5*k+1) h rfl (Sends.empty _)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Trio.Hold.Latch
