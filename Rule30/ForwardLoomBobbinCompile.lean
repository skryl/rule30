import Rule30.ForwardLoomBobbinBits

/-! Compile every ordinary Bobbin tape into the X/Y language with one
trailing zero. Every genuine input one gets an extra five zero ticks
during the first sweep. All rows of the source queue after that sweep
agree exactly, command for command, with one fixed time shift. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo
open HiddenTile.Ivy.Fifo (Word line table tick)

def chunk (b : Bool) := if b then [true,false] else [false]
def code (w : Word) : Word := [false,false,false] ++ w.flatMap chunk ++ [false]
def compiled (w : Word) := load (code w)
def block (b : Bool) := if b then true::O else [false]
def stretch (w : Word) := w.flatMap block
def start (w : Word) := 10*(code w).length+5
def lag (w : Word) := 45+10*w.length+15*w.count true

theorem codeLength (w : Word) :
    (code w).length=4+w.length+w.count true := by
  have e : (w.flatMap chunk).length=w.length+w.count true := by
    induction w with
    | nil => rfl
    | cons b w ih => cases b <;> simp [chunk,List.count_cons] at * <;> omega
  simp [code,e];omega

theorem stretchLength (w : Word) :
    (stretch w).length=w.length+5*w.count true := by
  unfold stretch
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [List.flatMap_cons,List.length_append,ih]
    cases b <;> simp [block,O,List.count_cons] <;> omega

theorem printedCode (w : Word) :
    printed (code w)=[false,false,false,false]++stretch w := by
  have e : printed (w.flatMap chunk ++ [false])=false::stretch w := by
    induction w with
    | nil => rfl
    | cons b w ih =>
      rw [List.flatMap_cons,List.append_assoc]
      have a (v : Word) :
          printed (chunk b++v)=printed (chunk b)++printed v := List.flatMap_append
      rw [a,ih]
      cases b <;> rfl
  exact congrArg (fun u=>false::false::false::u) e

theorem same (w : Word) (c : Digit) : scan c (stretch w)=scan c w := by
  induction w generalizing c with
  | nil => rfl
  | cons b w ih =>
    rw [stretch,List.flatMap_cons,←stretch,scan.append]
    have e : scan c (block b)=⟨c+1,if b then [c] else []⟩ := by decide +revert
    rw [e,ih]
    rfl

theorem startAt (w : Word) :
    line source (compiled w) (start w)=stretch w := by
  have e := printedAt (code w)
  rw [printedCode] at e
  have a := sweep (x:=[false,false,false,false]) e
  rw [show (scan (phase (10*(code w).length+1)) [false,false,false,false]).ones=[] from rfl,
    show children []=[] from rfl,List.append_nil] at a
  exact a

theorem recovery (w : Word) :
    turns (scan 0 (compiled w)) 2=scan 0 w := by
  rw [compiled,transduction,←step2,send,middlePrinted,printedCode,scan.append]
  exact same w 0

theorem partialSweep (x y : Word) :
    line source (compiled (x++y)) (start (x++y)+(stretch x).length)=
      stretch y++children (scan 0 x).ones := by
  have h := startAt (x++y)
  rw [stretch,List.flatMap_append] at h
  have e := sweep (x:=stretch x) (y:=stretch y) h
  rw [show phase (start (x++y))=0 by apply Fin.ext;change (10*(code (x++y)).length+5)%5=0;omega,
      same] at e
  exact e

theorem carried (x y : Word) (b : Bool) :
    let w := x++b::y
    let t := start w+(stretch x).length
    phase t=phase x.length ∧ line source (compiled w) t≠[] ∧
      tip (line source (compiled w) t)=b := by
  dsimp only
  rw [partialSweep,stretch,stretch,List.flatMap_cons]
  refine ⟨?_,?_⟩
  · rw [←stretch,stretchLength]
    apply Fin.ext
    change (10*(code (x++b::y)).length+5+(x.length+5*x.count true))%5=x.length%5
    omega
  cases b <;> exact ⟨List.cons_ne_nil _ _,rfl⟩

theorem joined (w : Word) :
    line source (compiled w) (lag w+w.length)=line source w w.length := by
  have a := partialSweep w []
  rw [List.append_nil] at a
  have e : start w+(stretch w).length=lag w+w.length := by
    rw [start,stretchLength,codeLength,lag];omega
  rw [e] at a
  have d := produced w 0
  rw [Nat.zero_add] at d
  exact a.trans d.symm

theorem continued (w : Word) (k : Nat) (l : w.length≤k) :
    line source (compiled w) (lag w+k)=line source w k := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le l
  clear l
  induction u with
  | zero => exact joined w
  | succ u ih =>
    let k := w.length+u
    have e : table source (lag w+k)=table source k := by
      change birth (phase (lag w+k))=birth (phase k)
      have a : phase (lag w+k)=phase k := by
        apply Fin.ext
        change (lag w+k)%5=k%5
        unfold lag;omega
      rw [a]
    change line source (compiled w) ((lag w+k)+1)=line source w (k+1)
    rw [tick,tick _ w,e,ih]

end Rule30.ForwardLoom.Bobbin.Fifo
