import Rule30.TagRelayApexBobbinRead
import Rule30.TagRelayApexBobbinCheck

/-! Only the second slot changes. After 420 more ticks the edited
message has completed its landing, with the same western half-line. -/
namespace Rule30.TagRelay.Apex.Bobbin
open HiddenTile HiddenTile.Holly
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open Routing.Op (LeftEq)
open Fir (view)
open Recurrent (toggle)
open ForwardLoom.Bobbin.Fifo (State Digit put)
set_option maxHeartbeats 2000000

def edit (x : Row) := toggle (run x 17132) 179
def output (x : Row) := run (edit x) 420

theorem single (x : Row) (j : Int) :
    edit x j≠run x 17132 j ↔ j=179 := Recurrent.toggle_one _ _ _

variable {x y : Row} {i : Nibble}

theorem forward (g : Ready x (step.issue spins y) i) (d : i∈[1,11]) :
    Ready (output x) y (move (partner i)) := by
  have r := received g
  have a : LeftEq (view (edit x) 179) (Land.supply (carry spins y)) := by
    intro s l
    rw [view,edit,toggle,if_neg (by omega)]
    exact r.1 s l
  have e : toggle (view (run x 17132) 179) (0+↑(0:Nat))=view (edit x) 179 := by
    funext s
    simp [toggle,view,edit,show (179:Int)+s=179 ↔ s=0 by omega]
  have b := Recurrent.changed r.2 0
  rw [e] at b
  have c := Home.Sixteen.Ready.after (k:=spins) (y:=y) (received_edit d a b)
  have f : Home.Sixteen.orbit (view (run (view (edit x) 179) 260) (-109)) spins=
      output x := by
    funext s
    rw [Home.Sixteen.orbit,Fir.view_run,Fir.view_run,Fir.view_run,←run_add,
      output,view,view,view,spins]
    congr 1 <;> omega
  rw [f] at c
  exact c

theorem edited (g : Prepared x i) (d : i∈[1,11]) :
    decode (edit x)=state (partner i) ∧ Prepared (output x) (move (partner i)) := by
  refine ⟨?_,forward (launch g) d⟩
  have a := bits (launch g)
  have e : decode (edit x)=decode (toggle (model i) 179) := by
    apply decode_eq <;> simp only [edit,toggle] <;>
      rw [a _ (by decide) (by decide)]
  rw [e]
  exact (show ∀j : Nibble,j∈[1,11] → decode (toggle (model j) 179)=state (partner j)
    by decide +kernel) i d

/-- The controlling bit is true for a second 3 and false for a second 2. -/
def pair (c : Bool) : Nibble := if c then 11 else 1
def front (c : Bool) : Nibble := if c then 14 else 0
def digit (c : Bool) : Digit := if c then 3 else 2
def written (c : Bool) : State := if c then ⟨1,[1]⟩ else ⟨0,[1,1]⟩

variable {c : Bool}

theorem generated (g : Prepared x 3) :
    decode (sample x 0)=⟨0,[4]⟩ ∧
    decode (sample x 1)=⟨0,put 0 4⟩ ∧
    Prepared (run x visit) (pair true) := by
  have a : (3 : Nibble)∈labels := by decide
  rw [reading g a,reading g a]
  exact ⟨rfl,rfl,ready g 1⟩

theorem arrived (g : Prepared x (pair c)) :
    Prepared (run x visit) (front c) ∧ Prepared (output x) (front (!c)) := by
  have a := ready g 1
  have b := forward (launch g) (show pair c∈[1,11] by cases c <;> decide)
  cases c <;> exact ⟨a,b⟩

theorem decision (g : Prepared x (front c)) :
    decode (sample x 0)=⟨0,[digit c,1]⟩ ∧ sample x 0 201=c ∧
    decode (sample x 1)=written c := by
  have a : front c∈labels := by cases c <;> decide
  have b : sample x 0 201=model (front c) 201 := bits (launch g) 201 (by decide) (by decide)
  rw [reading g a,reading g a,b]
  cases c <;> decide +kernel

/-- The two routes differ by a single physical cell in the generated
rear slot. On the next visit the head test is different, and it
actually suppresses one write and advances the write position. -/
theorem feedback (g : Prepared x (pair c)) :
    decode (run x 17132)=⟨0,[2,digit c]⟩ ∧
    run x 17132 179=(!c) ∧
    decode (edit x)=⟨0,[2,digit (!c)]⟩ ∧
    sample (run x visit) 0 201=c ∧ sample (output x) 0 201=(!c) ∧
    decode (sample (run x visit) 1)=written c ∧
    decode (sample (output x) 1)=written (!c) := by
  have a := values (launch g) (show pair c∈labels by cases c <;> decide)
  have b := bits (launch g) 179 (by decide) (by decide)
  have d := edited g (show pair c∈[1,11] by cases c <;> decide)
  obtain ⟨r,s⟩ := arrived g
  refine ⟨?_,?_,?_,(decision r).2.1,(decision s).2.1,(decision r).2.2,(decision s).2.2⟩
  · rw [a];cases c <;> rfl
  · rw [b];cases c <;> decide +kernel
  · rw [d.1];cases c <;> rfl

/-- A second generated 2 returns to the same editable rear slot every
four pops. The test can be delayed for arbitrarily many completed laps. -/
theorem recurring (g : Prepared x (pair false)) (n : Nat) :
    Prepared (run x (visit*(4*n))) (pair false) := by
  have a := ready g (4*n)
  rwa [(cycle _ (by decide : pair false∈live) n).1] at a

end Rule30.TagRelay.Apex.Bobbin
