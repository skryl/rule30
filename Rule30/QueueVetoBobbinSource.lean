import Rule30.QueueVetoBobbinShift

/-! The generated head at the fixed command is high exactly on
even parity. Either outcome is followed by the entire label in
independently generated two-record code. -/
namespace Rule30.QueueVeto.Bobbin
open ForwardLoom.Bobbin (X Y copies zeros)
open ForwardLoom.Bobbin.Fifo (scan children phase sweep printed load)
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Tower.Sentry.Canal hiding First first
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Ruler (frame)
open Parity (total odd)
open Window (parity invert)
set_option maxRecDepth 8192

def prelude (w : Word) := printed (bundle (invert w))++printed (strip false (total w))
def tail (b : Bool) := (printed (test b)).drop 2
def rest (w : Word) :=
  printed (strip (!parity w) (2*w.length+1-total w))++printed (bundle w)
def leading (w : Word) := (!parity w)::(tail (parity w)++rest w)
def prior (w : Word) := prelude w++[false]
def recall (w : Word) := leading w++printed (save w)++filler w.length
def appends (w : Word) := children (scan 1 (prior w)).ones
def tape (w : Word) := recall w++appends w

variable (w : Word)

theorem lead :
    printed (test (parity w))=false::(!parity w)::tail (parity w) := by
  cases parity w <;> rfl

theorem prepared :
    (current w (second w.length)).tape=prior w++recall w := by
  rw [receipt,records,split,strip,prior,prelude,recall,leading,rest]
  simp only [concatenate,lead,List.append_assoc,List.cons_append,List.nil_append]
  rw [filler,printedZeros]

theorem priorLength : (prior w).length=30*w.length+1 := by
  have := Window.both w
  rw [prior,prelude,List.length_append,List.length_append,(lengths _).1,(weighed _ _).2,
    invert,List.length_map]
  change 10*w.length+20*total (invert w)+20*total w+1=_
  omega

theorem weight : (appends w).length=5*w.length := by
  have h := combine (weigh (invert w)) (weighed false (total w)).1
  change mass (prelude w++[false])=_
  rw [prelude,firstAppend h,show mass [false]=0 from rfl]
  have := Window.both w
  omega

theorem leadLength : (leading w).length=50*w.length+39 := by
  have := Window.both w
  rw [leading,List.length_cons,List.length_append,rest,List.length_append,(weighed _ _).2,
    (lengths _).1,show (tail (parity w)).length=18 by cases parity w <;> rfl]
  omega

theorem extent_eq : (tape w).length=extent w.length := by
  rw [tape,List.length_append,recall,List.length_append,List.length_append,leadLength,
    (lengths w).2,filler,zeroLength,weight,extent]
  omega

theorem front :
    (current w (index w.length)).tape=tape w ∧ (tape w).length=extent w.length ∧
    ∃ v,tape w=(!parity w)::v := by
  refine ⟨?_,extent_eq w,⟨_,rfl⟩⟩
  have g := sweep (w:=input w) (x:=prior w) (y:=recall w) (t:=second w.length) (prepared w)
  rw [priorLength,show phase (second w.length)=1 by
    apply Fin.ext;change second w.length%5=1;unfold second;omega] at g
  exact g

theorem working : live program (input w) (index w.length+1) := by
  intro i l e
  have h := ForwardLoom.Bobbin.blank (input w) i (index w.length-i) e
  rw [Nat.add_sub_of_le (by omega)] at h
  change (current w (index w.length)).tape=[] at h
  obtain ⟨a,_,u,b⟩ := front w
  rw [a,b] at h
  cases h

theorem growth (n : Nat) : index n=2560*n+1162 := by
  unfold index second count;omega

theorem emitted (n : Nat) : Queue.Binary.emit program (index n) true=X := by
  have e : Queue.phase program (3*index n)=⟨2,by decide⟩ := by
    apply Fin.ext
    change 3*index n/3%5=2
    rw [growth];omega
  rw [Queue.Binary.emit,Queue.production,e];rfl

end Rule30.QueueVeto.Bobbin
