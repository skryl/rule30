import Rule30.BobbinLogicReturnCyclerTwinPulseRoute

/-! The next body high survives on all five branches. Rule 3 packets
contain one low, so that only this branch displaces its phase by
the front bank size modulo five. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Pulse
open Action (rep)
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

def pad (d : Digit) := [0,2,1,3,2][d.val]!

def block (k n t : Nat) := children (rep [reply n t+1] k)

def start (k n t : Nat) := stamp (sourceWord k n) (t+3)

def position (k n t : Nat) :=
  start k n t+((if reply n t=2 then 1 else 5)*k+pad (firstLabel n t))

def baseRule (n t : Nat) := (body n t).write+phase (pad (firstLabel n t))

def selected (k n t : Nat) := baseRule n t+(if reply n t=2 then phase k else 0)

theorem blockSize (k n t : Nat) : (block k n t).length=(if reply n t=2 then 1 else 5)*k := by
  induction k with
  | zero => rw [Nat.mul_zero];rfl
  | succ k ih =>
    change (birth (reply n t+1)++block k n t).length=_
    rw [List.length_append,ih,Nat.mul_succ,Nat.add_comm]
    rw [show ∀q : Digit,(birth (q+1)).length=if q=2 then 1 else 5 by decide]

theorem leading (d : Digit) : ∃w,birth d++birth (d+1)=List.replicate (pad d) false++true::w := by
  refine ⟨(birth d++birth (d+1)).drop (pad d+1),?_⟩
  decide +revert +kernel

theorem lineAt {n t : Nat} (k : Nat) (h : 0<n) (a : quiet n t) :
    phase (start k n t)=(body n t).write ∧
      ∃v,line source (sourceWord k n) (start k n t)=
        (block k n t++List.replicate (pad (firstLabel n t)) false)++true::v := by
  constructor
  · rw [start,stamp,←scan.write,←Fifo.read,returnPath k a];rfl
  obtain ⟨v,g⟩ := firstPair h t
  obtain ⟨w,e⟩ := leading (firstLabel n t)
  refine ⟨w++children v,?_⟩
  rw [start,stamp,produced,returnPath k a,pre,g,children,List.flatMap_append,
    List.flatMap_cons,List.flatMap_cons,←List.append_assoc (birth (firstLabel n t)) (birth _) _,e]
  simp only [block,children,List.append_assoc,List.cons_append]

theorem ruleAt {n t : Nat} (k : Nat) (h : 0<n) (a : quiet n t) :
    phase (position k n t)=selected k n t := by
  have add (i j : Nat) : phase (i+j)=phase i+phase j := Fin.ext (Nat.add_mod ..)
  rw [position,add,add,(lineAt k h a).1,selected,baseRule]
  split
  · rw [Nat.one_mul]
    exact (show ∀a b c : Digit,a+(b+c)=a+c+b by decide) _ _ _
  rw [show phase (5*k)=0 from Fin.ext (show 5*k%5=0 by omega)]
  exact (show ∀a b : Digit,a+(0+b)=a+b+0 by decide) _ _

theorem executes {n t : Nat} (k : Nat) (h : 0<n) (a : quiet n t) :
    let x := sourceWord k n
    let b := position k n t
    phase b=selected k n t ∧ ∃v,line source x b=true::v ∧ line source x (b+1)=v++birth (selected k n t) := by
  have e := ruleAt k h a
  obtain ⟨v,g⟩ := (lineAt k h a).2
  have j := sweep g
  rw [List.length_append,blockSize,List.length_replicate,←position] at j
  refine ⟨e,_,j,?_⟩
  dsimp only
  rw [HiddenTile.Ivy.Fifo.tick,j,←e]
  rfl

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Pulse
