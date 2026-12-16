import Rule30.DoubleTapePentRadixOpcodeQueue

/-! One cyclic program with several possible first high scan dates
and a quiet orbit that repeatedly writes high, low and high
commands from three successive queue results. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Opcode.Six
open Queue.Six (program fitsAll follows stateTable slot)
open Queue (tape)
open Seven.Six (rules rule app)
open Ivy.Fifo (line)
open Hub (first second third)

def Live (x : Row) := Loaded x program (tape 2)
def Issues (x : Row) (k : Nat) (b : Bool) := Command (run (orbit x k) 60489) b
def Rise (x : Row) (k : Nat) := Issues x k true ∧ ∀j,j<k → Issues x j false

variable {x : Row}

theorem scan {i : Value} (g : Loaded x program (tape i)) (k : Nat) :
    Issues x k (first (stateTable i (slot k))) := by
  have h := (g.after (fitsAll i) k).round.command
  rwa [follows,Queue.tape.round] at h

theorem dates :
    ∃e : Encoding, (∀i : Value, Loaded (e.row (tape i)) program (tape i)) ∧
      Rise (e.row [true]) 0 ∧ Rise (e.row [false,true]) 1 ∧
      Rise (e.row [false,false,true]) 2 ∧ ∀k,Issues (e.row []) k false := by
  obtain ⟨e,h⟩ := installation program
  refine ⟨e,fun _ => h _,
    ⟨scan (i:=0) (h _) 0,by intro j l;omega⟩,
    ⟨scan (i:=6) (h _) 1,?_⟩,⟨scan (i:=5) (h _) 2,?_⟩,?_⟩
  · intro j l
    have q : j=0 := by omega
    exact q.symm ▸ scan (i:=6) (h _) 0
  · intro j l
    have q : j=0 ∨ j=1 := by omega
    rcases q with rfl|rfl
    · exact scan (i:=5) (h _) 0
    exact scan (i:=5) (h _) 1
  intro k
  have u : ∀j : Queue.Six.Index,first (stateTable 4 j)=false := by decide +kernel
  have w := scan (i:=4) (h _) k
  rw [u] at w
  exact w

theorem quiet (g : Live x) (t : Nat) :
    ¬found x t ∧ ¬detector.fires (run x t) ∧ run x (t+417222) sensor=run x t sensor := by
  have a (k : Nat) : line program (tape 2) k≠[] := by
    rw [ne_eq,Queue.Six.empty]
    exact Bool.false_ne_true
  refine ⟨?_,?_,Loaded.heartbeat g (fitsAll 2) a t⟩
  · rw [Loaded.vertical g (fitsAll 2)]
    rintro ⟨r,_,e⟩
    exact a _ e
  rw [Loaded.spatial g (fitsAll 2)]
  rintro ⟨r,_,e⟩
  exact a _ e

theorem source (g : Live x) (b : Nat) : Ready (orbit x (Seven.Six.base b)) rules (Seven.Six.base b) 0 := by
  have h := Loaded.after g (fitsAll 2) (Seven.Six.base b)
  have e : slot (Seven.Six.base b)=3 := by
    apply Fin.ext
    change (if Seven.Six.base b<3 then Seven.Six.base b else 3+(Seven.Six.base b-3)%12)=3
    unfold Seven.Six.base
    split <;> omega
  rw [follows,e] at h
  exact h

theorem next (g : Live x) (b : Nat) :
    Ready (orbit x (Seven.Six.base b+1)) rules (Seven.Six.base b+1) 7 := by
  have h := (source g b).next
  rw [app,orbit,←run_add,←Nat.mul_succ] at h
  exact h

theorem productive (g : Live x) (b : Nat) :
    Ready (orbit x (Seven.Six.base b+2)) rules (Seven.Six.base b+2) 2 := by
  have h := (next g b).next
  rw [rule,orbit,←run_add,←Nat.mul_succ] at h
  exact h

def Cycle (x : Row) (b : Bool) (out : Value) :=
  Command (run x 60489) b ∧ run x 64452 2354=b ∧
  run x 65778 1742=first out ∧ run x 67104 1130=second out ∧ run x 68430 518=third out ∧
  Command (run x (period+60489)) (first out)

theorem cycle {i : Value} {n : Nat} (g : Ready x rules n i) (a : (rules n).isEmpty=false) :
    Cycle x (first i) (Seven.update (rules n) i) := by
  have r := g.round
  have b := r.branch.value
  rw [Seven.enable,a,Bool.not_false,Bool.and_true] at b
  have h := r.output.pins
  rw [Seven.Display,←run_add,←run_add] at h
  have u := g.issued.2
  rw [h.1] at u
  exact ⟨r.command,b,h.1,h.2.1,h.2.2,u⟩

theorem chain (g : Live x) (b : Nat) :
    Cycle (orbit x (Seven.Six.base b)) true 7 ∧
    Cycle (orbit x (Seven.Six.base b+1)) false 2 ∧
    Cycle (orbit x (Seven.Six.base b+2)) true 3 := by
  have a := cycle (source g b) (by rw [app];rfl)
  have u := cycle (next g b) (by rw [rule];rfl)
  have v := cycle (productive g b) (by rw [rule];rfl)
  rw [app] at a
  rw [rule] at u v
  exact ⟨a,u,v⟩

end Rule30.HiddenTile.Holly.Home.Radix.Opcode.Six
