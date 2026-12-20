import Rule30.BobbinRelayRailTwinStageFiveRun

/-!
In fourteen ordinary ticks one raw register emits a new payload state
and a neighboring operand. The following branch uses that very cell.
Only a fixed suffix follows the generated operand.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Five
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000

namespace Emit

def bits : Nat := 0x243037
def past := digits "22212002121022"
def out (a : State) : Bool := a==3
def payload := f 2 3 3 4 3
def next (a : State) := (Op.branch (out a)).eval (payload a)
def load (s : Tape) := Rec.concat bits.testBit 22 (Repeat.unscan past (branchRest s))
def seed (a : State) := code a + 16*bits
def packed (a : State) := Range.pack (seed a) 24
def result (a : State) := code (payload a)+16*(out a).toNat

theorem check (a : State) :
    free 24 (packed a) past.reverse=true ∧
    ∀i : Fin 5,Range.readCell (forward (packed a) 14) (21+i.val)=
      ((result a).testBit i.val,!(result a).testBit i.val) := by decide +revert +kernel

theorem mask (a : State) :
    (∀i : Fin 4,(seed a).testBit i.val=(code a).testBit i.val) ∧
    (∀i : Fin 22,(seed a).testBit (4+i.val)=bits.testBit i.val) := by decide +revert +kernel

variable {x s : Tape} {n : Nat} {a : State}

theorem enter (h : Holds x n a) (d : drop x (n+4)=load s) :
    Window x n 26 (seed a).testBit := by
  intro i hi
  by_cases l : i<4
  · exact (h i l).trans ((mask a).1 ⟨i,l⟩).symm
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 4≤i by omega)
  rw [←Nat.add_assoc]
  change drop x (n+4) j=_
  rw [d,load,Rec.concat,if_pos (by omega)]
  exact ((mask a).2 ⟨j,by omega⟩).symm

theorem emit (hn : 2≤n) (h : Holds x n a) (d : drop x (n+4)=load s) :
    Holds (steps x 14) (n+21) (payload a) ∧ steps x 14 (n+25)=out a ∧
    drop (steps x 14) (n+26)=branchRest s := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 2 j] at h d ⊢
  have r := Range.inside (l:=24) (enter h d)
  have g := free_ok r (check a).1
  have w := forward_ok 14 r
  have result_bits (i : Nat) (hi : i<5) :
      steps x 14 (j+2+21+i)=(result a).testBit i := by
    have u := w (21+i) (by omega)
    change fits (Range.readCell (forward (packed a) 14) (21+i)) _=true at u
    rw [(check a).2 ⟨i,hi⟩] at u
    rw [Nat.add_assoc (j+2)]
    generalize (steps x 14 (j+2+(21+i)))=b at u ⊢
    generalize (result a).testBit i=v at u ⊢
    cases v <;> cases b <;> first | rfl | contradiction
  refine ⟨?_,?_,?_⟩
  · have ok (a : State) (i : Fin 4) :
        (result a).testBit i.val=(code (payload a)).testBit i.val := by decide +revert +kernel
    exact fun i hi => (result_bits i (by omega)).trans (ok a ⟨i,hi⟩)
  · have ok (a : State) : (result a).testBit 4=out a := by decide +revert +kernel
    exact (result_bits 4 (by decide)).trans (ok a)
  unfold Future at g
  rw [List.length_reverse,List.reverse_reverse] at g
  change trace (steps x 14) (j+2+26) 14=past at g
  rw [Repeat.before,g,show j+2+26=j+2+4+22 by omega,Rec.split,d,load,Rec.tail,Repeat.packed]

theorem step (hn : 2≤n) (h : Holds x n a) (d : drop x (n+4)=load s) :
    Holds (steps x 22) (n+33) (next a) ∧ drop (steps x 22) (n+37)=s := by
  obtain ⟨b,e,t⟩ := emit hn h d
  have z := Five.branch (n:=n+21) (by omega) b t
  rw [show n+21+4=n+25 by omega,e,←steps_add] at z
  exact z

end Emit
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Five
