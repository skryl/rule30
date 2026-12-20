import Rule30.LampStopBankDualRun
import Rule30.LampStopBankDual

/-!
The first action of every doubled token exposes membership
in the retained bank. Clearing a high mark preserves the
parity of the input bank and reverses only the high register.
-/
namespace Rule30.LampStop.Bank.Dual
open TrackSpool
open TrackSpool.Duo (Action advance)
open TrackSpool.Duo.Twins
open Grid.Revisit.PhaseCounter
set_option Elab.async false
set_option maxHeartbeats 2200000

def knob (d : Bool) := if d then Wheel.Op.increment else Wheel.Op.rotate
def six (d : Bool) : List Wheel.Op :=
  [.increment,.increment,.increment,knob d,.increment,knob (!d)]
def incoming (d : Bool) (q : Quad.Q) :=
  Wheel.Part.first.send (Wheel.execute (six d) (pack q))

theorem word : ∀d,Wheel.compile (move (load d))=six d++[knob d,.rotate] := by
  decide +kernel

theorem light (d : Bool) (q : Quad.Q) :
    (d && !(incoming d q).val.testBit 1)=(d && !q.lo) := by
  rcases q with ⟨a,b⟩
  cases d <;> cases a <;> cases b <;> rfl

theorem address (q : Quad.Q) (l : q.lo=false) :
    incoming true q=Wheel.Survive.index q.hi := by
  rcases q with ⟨a,b⟩
  change a=false at l
  subst a;cases b <;> rfl

theorem plate (d : Bool) : (knob d).part=Wheel.Survive.part d := by cases d <;> rfl

variable {x w : Row} {j : Int} {q : Quad.Q} {d : Bool}
  (a : Wheel.Edge x j .a (pack q))
  (h : ∀r,r<j → x r=Wheel.tape j (Wheel.compile (move (load d))) w r)
include a h

theorem prepare :
    Wheel.Edge (run x 16761) (j-5925) .b (incoming d q) ∧
    ∀r,r<j-5925 → run x 16761 r=Wheel.placePart (Wheel.Survive.part d) (j-5925)
      (Wheel.placePart .third (j-6234) (Wheel.block .rotate (j-6545) w)) r := by
  rw [word] at h
  conv at h => intro r l; rhs; rw [Wheel.tape_append]
  obtain ⟨e,g⟩ := Wheel.flow a h
  rw [show (six d).length=6 from rfl] at e g
  simp only [Wheel.tape] at g
  conv at g => intro r l;rhs;rw [Wheel.block,plate]
  obtain ⟨p,k⟩ := Wheel.pass (a:=.first) e g
  rw [←run_add,show Wheel.Part.first.port (j-935*↑(6:Nat))=j-5925 by
    simp only [Wheel.Part.port,Wheel.Part.cost];omega] at p k
  rw [show j-935*↑(6:Nat)-315=j-5925 by omega,
      show j-935*↑(6:Nat)-624=j-6234 by omega,
      show j-935*↑(6:Nat)-935=j-6545 by omega] at k
  exact ⟨p,k⟩

theorem read :
    run x 16838 (j-5935)=(d && !q.lo) := by
  obtain ⟨e,g⟩ := prepare a h
  have r := Wheel.Survive.mark e g
  rw [←run_add,show j-5925-10=j-5935 by omega,light] at r
  exact r

def changed (x : Row) (j : Int) := Wheel.Edit.flip (run x 16838) (j-5935)

theorem recover (k : (d && !q.lo)=true) :
    Wheel.Edge (run (changed x j) 4338) (j-7480) .a
      (pack (Pair.changed (advance (load d) q))) ∧
    ∀r,r<j-7480 → run (changed x j) 4338 r=w r := by
  simp only [Bool.and_eq_true,Bool.not_eq_true] at k
  obtain ⟨rfl,l⟩ := k
  have l : q.lo=false := by simpa using l
  obtain ⟨e,g⟩ := prepare a h
  rw [address q l] at e
  obtain ⟨m,r⟩ := Wheel.Survive.recover e g
  rw [show j-5925-309=j-6234 by omega] at m r
  obtain ⟨p,f⟩ := Wheel.pass (a:=.third) m r
  have loc : Wheel.Part.third.port (j-6234)=j-6545 := by
    simp only [Wheel.Part.port,Wheel.Part.cost];omega
  rw [←run_add,loc,Wheel.Survive.changed,←run_add,show j-5925-10=j-5935 by omega] at p f
  obtain ⟨y,z⟩ := Wheel.step p f
  rw [←run_add,show j-6545-935=j-7480 by omega] at y z
  rw [show Wheel.Op.rotate.apply (Wheel.Part.third.send (Wheel.Survive.index q.hi))=
      pack (Pair.changed (advance (load true) q)) by
    rcases q with ⟨v,b⟩
    change v=false at l
    subst v;cases b <;> rfl] at y
  exact ⟨y,z⟩

end Rule30.LampStop.Bank.Dual
