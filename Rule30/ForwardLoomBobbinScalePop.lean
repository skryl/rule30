import Rule30.ForwardLoomBobbinScaleGate

/-! A single sequence of ordinary Bobbin sweeps sends two units to an
arbitrary zero continuation and five times n units to n units under the
chosen positive continuation. Neither choice depends on a run length. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Scale
open Action (act below rep)

def ring : Tape := [2,3,0,2,3,0,0,2,1,3,4,1,3,3,1,2,0,1,2]
def finish : Tape := [1,2,2,4,1,1,4,4,1,3,4,4,4,4,4,4,4,4,3,3,4]

theorem active :
    act block (outlet false)=outlet false ∧ below block (outlet false)=ring := by
  apply pass.sound
  decide +kernel

theorem finalStep :
    act ring finish=finish ∧ below ring finish=[4] := by
  apply pass.sound
  decide +kernel

theorem move (a b : Tape) (n : Nat) :
    turns ⟨0,gate a b++rep block n⟩ 5=⟨0,a++rep ring n⟩ := by
  have d := choose false a b
  have c := copies active n
  have g : 0::act (rep block n) (outlet false)=inlet false++[0] := by rw [c.1];rfl
  have z := joined d.1 g
  rw [d.2,c.2] at z
  exact z

theorem switchTo (a b : Tape) :
    turns ⟨2,gate a b++remnant⟩ 5=⟨3,b++[3,3]⟩ := by
  have g : 2::act remnant (outlet true)=inlet true++[3] ∧
      below remnant (outlet true)=[3,3] := by decide +kernel
  have d := choose true a b
  have z := joined d.1 g.1
  rw [d.2,g.2] at z
  exact z

def countDown (a : Tape) := code 0 finish a
def goTo (s : State) := Exact.key 3 ⟨2,code 4 (List.replicate 19 4) (Exact.key 4 s)⟩
def pop (a : Tape) (s : State) := beginAt (gate (countDown a) (goTo s))

theorem decrement (a : Tape) (n : Nat) :
    turns ⟨0,countDown a++rep ring n⟩ 21=start a n := by
  have c := copies finalStep n
  rw [countDown,show 21=finish.length by rfl,(written ..).run c.1,c.2]
  rfl

theorem skip (v : Tape) :
    turns ⟨3,Exact.key 3 ⟨2,v⟩++[3,3]⟩ 1=⟨4,v⟩ := by
  change send 3 (Exact.key 3 ⟨2,v⟩++[3,3])=_
  rw [send.append,Exact.unlock]
  change State.mk 4 (v++[])=_
  rw [List.append_nil]

theorem wait19 (v : Tape) : turns ⟨4,code 4 (List.replicate 19 4) v⟩ 19=⟨4,v⟩ := by
  have h := (written 4 (List.replicate 19 4) v).run (Action.none _)
  rw [List.append_nil,List.length_replicate,show below [] (List.replicate 19 4)=[] by rfl,
    List.append_nil] at h
  exact h

theorem delay (s : State) : turns ⟨3,goTo s++[3,3]⟩ 21=s := by
  rw [goTo,show 21=1+19+1 by rfl,turns.add,turns.add,skip,wait19]
  exact Exact.unlock _ _

theorem positive (a : Tape) (s : State) (n : Nat) :
    turns (start (pop a s) (5*n)) 35=start a n := by
  rw [pop,show 35=9+5+21 by rfl,turns.add,turns.add,beginAt,(written ..).large,move,decrement]

theorem zero (a : Tape) (s : State) :
    turns (start (pop a s) 2) 35=s := by
  rw [pop,show 35=9+5+21 by rfl,turns.add,turns.add,beginAt,(written ..).small,switchTo,delay]

end Rule30.ForwardLoom.Bobbin.Fifo.Scale
