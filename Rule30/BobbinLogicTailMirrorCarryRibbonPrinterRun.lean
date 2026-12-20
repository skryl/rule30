import Rule30.BobbinLogicTailMirrorCarryRibbonPrinter

/-! A single binary source word supplies the complete prefix of a
printer run. Only the control beyond the returning seed is preloaded
for a horizon. Its contents do not depend on the initial ages. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Carry.Ribbon.Printer
open Action (rep act below)
open Drift (Sends convert realizes)
open HiddenTile.Ivy.Fifo (line)
set_option Elab.async false
set_option maxHeartbeats 550000
set_option maxRecDepth 16000

def input (xs : List Nat) (c : Tape) :=
  Energy.literal 0 (block xs++seed++c)

def output (xs : List Nat) (n : Nat) (s : State) :=
  pre (block (shift xs n++ages n)++seed) s

theorem sizes (n : Nat) :
    (rep feed n).length=9*n ∧ (rep exit n).length=9*n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n h =>
    rw [rep.back,rep.back exit,List.length_append,List.length_append,
      h.1,h.2,Nat.mul_succ]
    exact ⟨rfl,rfl⟩

theorem run (xs : List Nat) (n : Nat) (c : Tape) (q : Digit)
    (h : 0::act c (rep exit n)=rep feed n++[q]) :
    turns (scan 0 (input xs c)) (9*n)=output xs n ⟨q,below c (rep exit n)⟩ := by
  have d : Sends (rep exit n) c (act c (rep exit n)) (below c (rep exit n)) :=
    ⟨rfl,rfl⟩
  have a := (steps xs n).join d
  have e := Fifo.Scale.closes (p:=0) (q:=q)
    (a:=block xs++seed++c) (i:=rep feed n) (by rw [a.1,h])
  rw [a.2,(sizes n).1] at e
  rw [input,Energy.install]
  exact e

def relay (n : Nat) (q : Digit) := (rep feed (n+1)).tail++[q]
def control (n : Nat) (s : State) := convert (rep exit (n+1)) (relay n s.write) s.ones

theorem supply (n : Nat) (s : State) :
    Sends (rep exit (n+1)) (control n s) (relay n s.write) s.ones := by
  apply realizes
  rw [relay,List.length_append,List.length_tail,(sizes (n+1)).1,(sizes (n+1)).2]
  simp only [List.length_cons,List.length_nil]
  omega

theorem close (n : Nat) (s : State) :
    0::act (control n s) (rep exit (n+1))=rep feed (n+1)++[s.write] := by
  rw [(supply n s).1]
  rfl

theorem entire (xs : List Nat) (n : Nat) (s : State) :
    turns (scan 0 (input xs (control n s))) (9*(n+1))=output xs (n+1) s := by
  rw [run _ _ _ _ (close n s),(supply n s).2]

theorem binary (xs : List Nat) (n : Nat) (s : State) :
    let x := input xs (control n s)
    read x (stamp x (9*(n+1)))=output xs (n+1) s := by
  dsimp only
  rw [Fifo.exact,entire]

theorem halt (xs : List Nat) (n : Nat) (s : State) :
    (∃t,line source (input xs (control n s)) t=[]) ↔ drains (output xs (n+1) s) := by
  rw [Fifo.halt,Depth.drop _ (9*(n+1)),entire]

theorem partialClock (i j : Nat) (s : State) :
    0::act (control (i+j) s) (rep exit i)=rep feed i++[0] := by
  have a := close (i+j) s
  rw [Nat.add_assoc i j 1,rep.add,rep.add feed i,
    Action.extend,←List.cons_append,List.append_assoc] at a
  have b : (rep feed (j+1))++[s.write]=0::relay j s.write := by rfl
  rw [b,show (0:Digit)::relay j s.write=[0]++relay j s.write by rfl,←List.append_assoc] at a
  apply List.append_inj_left a
  rw [List.length_cons,Action.length,List.length_append,(sizes i).1,(sizes i).2]
  rfl

theorem partialRun (xs : List Nat) (n : Nat) (s : State) (i : Nat) (a : i ≤ n) :
    let x := input xs (control n s)
    read x (stamp x (9*i))=output xs i ⟨0,below (control n s) (rep exit i)⟩ := by
  dsimp only
  rw [Fifo.exact]
  apply run
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le a
  exact partialClock i j s

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Carry.Ribbon.Printer
