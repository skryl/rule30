import Rule30.ForwardLoomBobbinPop

/-! An arbitrary string of X/Y records followed by one zero is a
transducer. Each X increments a counter modulo five. Each Y writes
the current count plus two into the next queue of one positions. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo
open HiddenTile.Ivy.Fifo (Word line)
open Logic (bit)

def load (u : Word) := u.flatMap bit ++ [false]
def letters (u : Word) := u.map (fun b=>if b then (2 : Digit) else 1)
def middle (u : Word) := u.map (fun b=>if b then (2 : Digit) else 3)
def printed (u : Word) := u.flatMap (fun b=>if b then X else [false])

def count (q : Digit) : Word → State
  | [] => ⟨q,[]⟩
  | false::u => count (q+1) u
  | true::u => pre [q+1] (count q u)

theorem load.length (u : Word) : (load u).length=5*u.length+1 := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    rw [load,List.flatMap_cons,List.append_assoc,←load,List.length_append,ih,
      List.length_cons,show (bit b).length=5 by cases b <;> rfl]
    omega

theorem input (u : Word) : scan 0 (load u)=⟨1,letters u⟩ := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    rw [load,List.flatMap_cons,List.append_assoc,←load,scan.append]
    cases b
    · rw [show (scan 0 (bit false)).write=0 from rfl,ih];rfl
    rw [show (scan 0 (bit true)).write=0 from rfl,ih];rfl

theorem step1 (u : Word) : send 1 (letters u)=⟨1,middle u⟩ := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    rw [letters,List.map_cons,send.cons,←letters]
    cases b
    · rw [show next 1 (if false then 2 else 1)=1 from rfl,ih];rfl
    rw [show next 1 (if true then 2 else 1)=1 from rfl,ih];rfl

theorem step2 (u : Word) (q : Digit) : send q (middle u)=count q u := by
  induction u generalizing q with
  | nil => rfl
  | cons b u ih =>
    rw [middle,List.map_cons,send.cons,←middle,ih]
    cases b <;> rfl

theorem transduction (u : Word) :
    turns (scan 0 (load u)) 2=count 1 u := by
  rw [input,turns,turns,turns]
  change turn (send 1 (letters u))=_
  rw [step1]
  exact step2 _ _

theorem lettersLength (u : Word) : (children (letters u)).length=5*u.length := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    rw [letters,List.map_cons,←letters,children,List.flatMap_cons,
      List.length_append,←children,ih,List.length_cons]
    have a : (birth (if b then 2 else 1)).length=5 := by cases b <;> rfl
    rw [a];omega

theorem middlePrinted (u : Word) : children (middle u)=printed u := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    rw [middle,List.map_cons,←middle,children,List.flatMap_cons,←children,ih]
    cases b <;> rfl

theorem time (u : Word) : stamp (load u) 2=10*u.length+1 := by
  have e := produced (load u) 0
  change line source (load u) (0+(load u).length)=children (scan 0 (load u)).ones at e
  rw [input] at e
  rw [stamp,stamp,stamp,show line source (load u) 0=load u from rfl,e]
  change 0+(load u).length+(children (letters u)).length=_
  rw [load.length,lettersLength]
  omega

theorem printedAt (u : Word) : line source (load u) (10*u.length+1)=printed u := by
  rw [←time,stamp,produced,exact,input,turns,turns]
  change children (send 1 (letters u)).ones=_
  rw [step1]
  exact middlePrinted _

theorem count.append (u v : Word) (q : Digit) :
    count q (u++v)=pre (count q u).ones (count (count q u).write v) := by
  induction u generalizing q with
  | nil => rfl
  | cons b u ih =>
    cases b
    · rw [List.cons_append,count,count,ih]
    rw [List.cons_append,count,count,ih]
    exact (pre.assoc _ _ _).symm

theorem finalCount (u : Word) (q : Digit) :
    (count q u).write=q+phase (u.count false) := by
  induction u generalizing q with
  | nil => change q=q+0;decide +revert
  | cons b u ih =>
    have e (a d : Digit) : a+1+d=a+(d+1) := by decide +revert
    cases b <;> simp [List.count_cons,count,pre,ih,phase.add,e]

theorem prefixDigit (u v : Word) :
    (turns (scan 0 (load (u++true::v))) 2).ones=
      (count 1 u).ones ++ ((2+phase (u.count false))::(count (count 1 u).write v).ones) := by
  rw [transduction,count.append,count]
  have e : (count 1 u).write+1=2+phase (u.count false) := by
    have a (d : Digit) : 1+d+1=2+d := by decide +revert
    rw [finalCount,a]
  rw [e]
  rfl

end Rule30.ForwardLoom.Bobbin.Fifo
