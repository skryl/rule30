import Rule30.QueueVetoClashHalt

/-! Translate the FIFO computation back to ordinary source steps.
The whole tape at the start of the fourth generated pass and
the exact number of commands so far are independent of any
evaluation carried out in the receiver. -/
namespace Rule30.QueueVeto.Clash
open Compare (Pairs same Board)
open HiddenTile.Ivy.Fifo (Word)
open ForwardLoom.Bobbin (X Y)
open ForwardLoom.Bobbin.Fifo (State Digit Tape scan children send phase sweep printed load turn turns)
open ForwardLoom.Bobbin.Fifo.Clash (nums chunk tags)
open Rotor.Front.Pair.Compass.Queue.Binary (age body)
open Bobbin (program)
set_option maxRecDepth 8192
open ForwardLoom.Bobbin.Fifo (stamp produced exact)
open ForwardLoom.Bobbin.Fifo.Clash (bit)
open HiddenTile.Ivy.Fifo (line)

def stage (n : Nat) := 184380*n+6495
def index (n : Nat) := stage n+(120*n+3)
def extent (n : Nat) := 360*n+32

theorem growth (n : Nat) : index n=184500*n+6498 := by unfold index stage;omega

theorem printedLength (u : Word) : (printed (tags u)).length=10*u.length+4 := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [tags,List.flatMap_cons,List.append_assoc,←tags,Bobbin.concatenate,List.length_append,
      ih,List.length_cons,show (printed (bit a)).length=10 by cases a <;> rfl];omega

variable (ps : Pairs)

theorem timeTwo : stamp (input ps) 2=154800*ps.length+5441 := by
  rw [input,ForwardLoom.Bobbin.Fifo.time,recordsLength];omega

theorem timeThree : stamp (input ps) 3=180600*ps.length+6345 := by
  have d : line ForwardLoom.Bobbin.source (input ps) (stamp (input ps) 2)=
      printed (records ps) := by
    rw [input,ForwardLoom.Bobbin.Fifo.time,ForwardLoom.Bobbin.Fifo.printedAt]
  rw [stamp,d,timeTwo,records,printedLength,bankLength];omega

theorem timeFour : stamp (input ps) 4=stage ps.length := by
  have e := produced (input ps) (stamp (input ps) 2)
  rw [ForwardLoom.Bobbin.Fifo.exact,loaded] at e
  change line ForwardLoom.Bobbin.source (input ps) (stamp (input ps) 3)=
    children (nums (bank ps)) at e
  rw [stamp,e,timeThree,(release ps).amount,stage];omega

theorem prepared : (current ps (stage ps.length)).tape=children (second ps) := by
  have e := produced (input ps) (stamp (input ps) 3)
  rw [ForwardLoom.Bobbin.Fifo.exact,(generations ps).1] at e
  rw [←timeFour]
  exact e

def before (ps : Pairs) := children (first ps)++low (80*(ps.length-bad ps)+3)
def pattern := (children packet).drop 3
def after (ps : Pairs) := low (80*bad ps)++pattern++children (last ps)
def tape (ps : Pairs) := after ps++children (remain ps)

theorem ready : (current ps (stage ps.length)).tape=before ps++after ps := by
  have g : children packet=low 3++pattern := rfl
  rw [prepared,second,childrenAppend,childrenAppend,childrenAppend,silent,g,before,after]
  have z : low (80*ps.length)++low 3=low (80*(ps.length-bad ps)+3)++low (80*bad ps) := by
    rw [lowSum,lowSum,show 80*ps.length+3=80*(ps.length-bad ps)+3+80*bad ps by
      have := (measure ps).1;omega]
  simp only [List.append_assoc]
  rw [←List.append_assoc (low (80*ps.length)) (low 3),z,List.append_assoc]

theorem span : (before ps).length=120*ps.length+3 := by
  have := (measure ps).1
  rw [before,List.length_append,(firstStep ps).amount,low,List.length_replicate];omega

theorem prior : (scan 0 (before ps)).ones=remain ps := by
  have z : (scan 0 (children (first ps)))=⟨0,remain ps⟩ := (firstStep ps).run
  have e (d : Digit) (n : Nat) : (scan d (low n)).ones=[] := by
    induction n generalizing d with
    | zero => rfl
    | succ n ih => exact ih (d+1)
  rw [before,ForwardLoom.Bobbin.Fifo.scan.append,z]
  change remain ps++(scan 0 (low _)).ones=_
  rw [e,List.append_nil]

theorem selected : (current ps (index ps.length)).tape=tape ps := by
  have g := sweep (w:=input ps) (t:=stage ps.length) (x:=before ps) (y:=after ps) (ready ps)
  rw [span,show phase (stage ps.length)=0 by
    apply Fin.ext;change stage ps.length%5=0;unfold stage;omega,prior] at g
  exact g

theorem tapeLength : (tape ps).length=extent ps.length := by
  have := (measure ps).1
  rw [tape,List.length_append,after,List.length_append,List.length_append,
    low,List.length_replicate,show pattern.length=32 from rfl,(lastStep ps).amount,
    remain,(runOn _).1.amount,extent]
  omega

end Rule30.QueueVeto.Clash
