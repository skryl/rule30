import Rule30.BobbinLogicReturnProcessorProgram

/-! Actual source prediction for arbitrary circuits. One fixed residue-1
marker supplies the final five bits. The closing identity forces all
advertised phase packets on the ordinary binary orbit. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Query.Processor
open Action (act below)
open Drift (Sends)
open Frame
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def payload (last : Inst) (cs : List Inst) := compile 0 last cs ++ [1]
def sourceWord (last : Inst) (cs : List Inst) := Energy.literal 1 (payload last cs)

theorem marker (n : Nat) : Emits (spent n) [1] (spent n) [1] := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    rw [spent_one]
    have m : Sends (phases done) [1] (phases done) [1] := by
      apply Reel.sound; decide +kernel
    exact .cons m (Nat.le_refl _) ih

theorem closes (n : Nat) : 1::marks (spent n)=marks (blank n)++[1] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [spent_one,blank_one,marks,marks,List.flatMap_cons,List.flatMap_cons,←marks,←marks,
        List.append_assoc,←ih]
    rfl

theorem marked (last : Inst) (cs : List Inst) :
    Emits (blank cs.length) (payload last cs) (spent cs.length)
      (resultCode (eval [] last cs)++[1]) :=
  (running last cs).join (marker _)

theorem packetRun (last : Inst) (cs : List Inst) :
    turns ⟨1,payload last cs⟩ (10*cs.length) =
      ⟨1,resultCode (eval [] last cs)++[1]⟩ := by
  have e := (marked last cs).route
  have c := Scale.closes (a:=payload last cs) (p:=1) (q:=1) (i:=marks (blank cs.length))
    (by rw [e.1,closes])
  rw [e.2,marks_length,blank,List.length_replicate] at c
  exact c

theorem report (b : Bool) :
    turn ⟨1,resultCode b++[1]⟩=⟨3+bit b,[bit b]⟩ := by cases b <;> rfl

theorem exactQueue (last : Inst) (cs : List Inst) :
    sweepWord (sourceWord last cs) (10*cs.length+2) =
      birth (bit (eval [] last cs)) := by
  rw [sweepWord,stamp,produced,Fifo.exact,sourceWord,Energy.install,
      turns,packetRun,report]
  change children [bit (eval [] last cs)]=_
  rw [children,List.flatMap_singleton]

theorem prediction (last : Inst) (cs : List Inst) :
    third (sweepWord (sourceWord last cs) (10*cs.length+2)) =
      some (eval [] last cs) := by
  rw [exactQueue]
  cases eval [] last cs <;> rfl

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Query.Processor
