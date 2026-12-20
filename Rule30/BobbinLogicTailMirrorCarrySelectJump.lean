import Rule30.BobbinLogicTailMirrorCarrySelectCursor

/-! Nine sweeps from one live bit and a population to either of two
arbitrary successor states, preserving the entire population. The
standalone form needs only one terminal word, to the right of the bank. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Carry.Select
open Drift (Sends convert realizes)
open HiddenTile.Ivy.Fifo (line)
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 550000

def launch (f : Bool → State) := Latch.writeState 4 ⟨4,states f⟩
def script (f : Bool → State) := convert (Gate.stem .zero) [4,1,4,4] (launch f)
def initial (r : Bank) (f : Bool → State) := State.mk 0 (r.data++script f)
def target (r : Bank) (f : Bool → State) := pre (ones r.units) (f r.low)

theorem direct (f : Bool → State) : send 4 (launch f)=⟨4,states f⟩ := Latch.state _ _

theorem alternate (f : Bool → State) : send 0 (launch f)=⟨0,Suffix.rotate 1 (states f)⟩ := by
  have a := Suffix.translate (launch f) 1 4
  rw [direct] at a
  have b := Action.translate (launch f) 4
  rw [direct] at b
  have c : (send 0 (launch f)).write=0 :=
    (show ∀p : Digit,4=4+p → p=0 by decide) _ b
  change (send 0 (launch f)).ones=Suffix.rotate 1 (states f) at a
  cases z : send 0 (launch f) with
  | mk p w =>
    rw [z] at c a
    change w=Suffix.rotate 1 (states f) at a
    change p=0 at c
    rw [c,a]

theorem fire (r : Bank) (v : Tape) :
    turns ⟨0,r.data++convert (Gate.stem .zero) [4,1,4,4] v⟩ 5=Gate.result r .zero v := by
  let q := Gate.cursor .zero r.low
  have a := (keep (Gate.retain .zero) r.units).join (Gate.drive .zero r.low)
  have b : Sends (Gate.stem .zero) (convert (Gate.stem .zero) [4,1,4,4] v) [4,1,4,4] v :=
    realizes _ _ _ rfl
  have c : Sends [q] v [(send q v).write] (send q v).ones :=
    Sends.row rfl
  have h := a.join (b.thenRun c)
  have e := Scale.closes (p:=0) (q:=(send q v).write)
    (a:=(ones r.units++marker r.low)++convert (Gate.stem .zero) [4,1,4,4] v) (i:=Gate.clock .zero) (by rw [h.1];rfl)
  rw [h.2] at e
  exact e

theorem arm (r : Bank) (f : Bool → State) :
    turns (initial r f) 5=Gate.result r .zero (launch f) := fire _ _

theorem returnAt (r : Bank) (f : Bool → State) :
    turns (Gate.result r .zero (launch f)) 4=target r f := by
  have a := (keep (retain r.low) r.units).join (readMark r.low)
  have h := a.join (choose f r.low)
  have e := Scale.closes (p:=Gate.cursor .zero r.low) (q:=(f r.low).write)
    (a:=(ones r.units++Gate.last .zero r.low)++view r.low (states f))
    (i:=clock r.low) (by rw [h.1];cases r.low <;> rfl)
  rw [h.2,List.append_nil,show (clock r.low).length=4 by cases r.low <;> rfl] at e
  have s : send (Gate.cursor .zero r.low) (launch f)=
      ⟨Gate.cursor .zero r.low,view r.low (states f)⟩ := by
    cases r.low
    · exact direct _
    · exact alternate _
  rw [Gate.result,s]
  exact e

theorem jump (r : Bank) (f : Bool → State) :
    turns (initial r f) 9=target r f := by
  rw [show 9=5+4 from rfl,turns.add,arm,returnAt]

def input (r : Bank) (t : List Op) (f : Bool → State) := Gate.word r t .zero (launch f)

theorem program (r : Bank) (t : List Op) (f : Bool → State) :
    turns (scan 0 (input r t f)) (elapsed t+9)=target (execute r t) f := by
  rw [input,show elapsed t+9=elapsed t+(Gate.clock .zero).length+4 by rw [Nat.add_assoc];rfl,
    turns.add,Gate.run,returnAt]

theorem halt (r : Bank) (t : List Op) (f : Bool → State) :
    (∃i,line source (input r t f) i=[]) ↔ drains (target (execute r t) f) := by
  rw [Fifo.halt,Depth.drop _ (elapsed t+9),program]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Carry.Select
