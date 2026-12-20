import Rule30.BobbinLogicTailMirrorCarryRibbonRun

/-! A constant two-way script and a separate executable binary word.
Both arms first return the stored word untouched. Cursor zero keeps
reading it in a two-sweep loop. Cursor two turns it into the specified
state of the original five-rule FIFO without any externally supplied
command or data-dependent change to the script. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Carry.Ribbon.Boot
open Drift (Sends)
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000

def cell (d : Digit) : Word :=
  List.replicate (d-3).val true ++ [false] ++ List.replicate (5-(d-3).val) true
def header (p : Digit) : Word := List.replicate (5+(p-2).val) true
def code (s : State) := s.ones.flatMap cell ++ header s.write
def loaded (s : State) (p : Digit) := State.mk p (tape (code s))

theorem block (d : Digit) : Sends [2,2] (tape (cell d)) [2,2] [d] := by
  apply Reel.sound
  decide +revert +kernel

theorem cursor (p : Digit) : Sends [2,2] (tape (header p)) [2,p] [] := by
  apply Reel.sound
  decide +revert +kernel

theorem payload (v : Tape) : Sends [2,2] (tape (v.flatMap cell)) [2,2] v := by
  induction v with
  | nil => exact Sends.empty _
  | cons d v ih =>
    rw [List.flatMap_cons,tape,List.map_append]
    exact (block d).join ih

theorem release (s : State) : turns (loaded s 2) 2=s := by
  have h := (payload s.ones).join (cursor s.write)
  have e := Scale.closes (p:=2) (q:=s.write)
    (a:=tape (s.ones.flatMap cell)++tape (header s.write)) (i:=[2,2])
    (by rw [h.1];rfl)
  rw [h.2,List.append_nil] at e
  rw [loaded,code,tape,List.map_append]
  exact e

theorem idle (w : Word) : Sends [0,0] (tape w) [0,0] (tape w) := by
  induction w with
  | nil => exact Sends.empty _
  | cons d w ih =>
    have e : Sends [0,0] [bit d] [0,0] [bit d] := by
      cases d <;> exact ⟨rfl,rfl⟩
    exact e.join ih

theorem cycle (s : State) (k : Nat) : turns (loaded s 0) (2*k)=loaded s 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,turns.add,ih]
    have h := idle (code s)
    have e := Scale.closes (p:=0) (q:=0) (a:=tape (code s)) (i:=[0,0]) (by rw [h.1];rfl)
    rw [h.2] at e
    exact e

theorem live (s : State) : ¬drains (loaded s 0) := by
  have h : Over (Safe 0) (tape (code s)) := by
    intro d hd
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hd
    cases b <;> decide
  apply Mirror.live (.inl rfl) h
  have e : header s.write≠[] := by
    intro g
    have l := congrArg List.length g
    rw [header,List.length_replicate,List.length_nil] at l
    omega
  simp [tape,code,e]

theorem length (s : State) : (code s).length=6*s.ones.length+5+(s.write-2).val := by
  have e (v : Tape) : (v.flatMap cell).length=6*v.length := by
    induction v with
    | nil => rfl
    | cons d v ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,ih,
        show (cell d).length=6 from (show ∀x,(cell x).length=6 by decide) d]
      omega
  rw [code,List.length_append,e,header,List.length_replicate]
  omega

def select (b : Bool) : Digit := if b then 2 else 0
def start (s : State) (b : Bool) := word ⟨0,b⟩ [.literal (code s)] select

theorem stored (s : State) (b : Bool) :
    let w := start s b
    read w (stamp w 10)=loaded s (select b) := by
  have h := observed ⟨0,b⟩ [.literal (code s)] select
  simpa only [last,List.flatMap_cons,List.flatMap_nil,get,List.append_nil,
    loaded,start,show ones 0=[] by rfl,List.nil_append] using h

theorem on (s : State) :
    let w := start s true
    read w (stamp w 12)=s := by
  let w := start s true
  have g : turns (scan 0 w) 10=loaded s 2 := (Fifo.exact w _).symm.trans (stored s true)
  dsimp only
  rw [Fifo.exact,show 12=10+2 by rfl,turns.add,g,release]

theorem off (s : State) (k : Nat) :
    let w := start s false
    read w (stamp w (10+2*k))=loaded s 0 := by
  let w := start s false
  have g : turns (scan 0 w) 10=loaded s 0 := (Fifo.exact w _).symm.trans (stored s false)
  dsimp only
  rw [Fifo.exact,turns.add,g,cycle]

theorem halt (s : State) (b : Bool) :
    (∃i,line source (start s b) i=[]) ↔ b=true ∧ drains s := by
  rw [Fifo.halt,Depth.drop _ 10,←Fifo.exact,stored]
  cases b with
  | false => exact iff_of_false (live s) (fun h => Bool.false_ne_true h.1)
  | true =>
    change drains (loaded s 2) ↔ _
    rw [Depth.drop _ 2,release]
    simp

theorem binary (w : Word) (b : Bool) :
    (∃i,line source (start (scan 0 w) b) i=[]) ↔ b=true ∧ ∃i,line source w i=[] := by
  rw [halt,Fifo.halt w]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Carry.Ribbon.Boot
