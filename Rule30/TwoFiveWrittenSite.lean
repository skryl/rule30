import Rule30.TwoFiveWrittenTap

/-! Every pass has the same physical intervention sites exactly
39 ticks before its return, irrespective of the width and countdown.
At leading digit one, cell 24 is the new low bit and cells 18 and 21
are constant. Editing only cell 24 reverses the packet choice. -/
namespace Rule30.Two.Feedback.Five.Written.Pass
open Recurrent Routing.Op
open Rotor.Front (shift)

def cut (p : Pass) (x : Row) := run x (p.period-39)
def source (p : Pass) (s : State) := p.number.carry (p.select s)

theorem address (p : Pass) (x : Row) :
    p.number.returnRow (p.launch x)=shift (p.cut x) 18 := by
  have c (u : Operand) (x : Row) :
      u.returnRow x=Guarded.after x u.debit.ticks u.debit.cells := rfl
  rw [c,launch,issued_at,Guarded.after_after,Guarded.after_after,← Nat.add_assoc,
    ← Nat.add_assoc]
  obtain ⟨t,w⟩ := p.costs
  funext i
  rw [Guarded.after,shift,shift,Ruler.frame,cut]
  congr 1 <;> omega

private theorem join (x : Row) : frame (shift x 18) 3=run x 39 := by
  funext i
  change run (fun j => x (j-(-18))) 39 (i-18)=_
  rw [translate,show i-18- -18=i by omega]

variable {p : Pass} {x y : Row} {s : State}

theorem screen (h : Held x (p.make y) s) :
    LeftEq (shift (p.cut x) 18) (Packet.load y) ∧
    Rule30.Packet.Has (shift (p.cut x) 18) 0 9 (Packet.bits p.number.hi (p.source s)) := by
  obtain ⟨b,e,u,r⟩ := release h
  rw [← p.address,source,← b,← e]
  refine ⟨?_,(send h).1.written.leading⟩
  have a := Rearm.tile.send (x:=p.launch x) (d:=p.number.debit) (y:=Packet.load y) u r
  rw [Rearm.shift_next] at a
  exact a.2.1

theorem sites (h : Held x (p.make y) s) (one : p.number.hi=1) :
    p.cut x 18=false ∧ p.cut x 21=false ∧ p.cut x 24=(!p.source s) ∧
    p.cut x 25=p.source s := by
  have v := (screen h).2
  rw [one] at v
  refine ⟨(v 0 (by decide)).symm.trans ?_,(v 3 (by decide)).symm.trans ?_,
    (v 6 (by decide)).symm.trans ?_,(v 7 (by decide)).symm.trans ?_⟩ <;>
    cases p.source s <;> decide

theorem sensitive (h : Held x (p.make y) s) (one : p.number.hi=1) :
    Held (run (toggle (p.cut x) 24) 39) y (Packet.result 1 (!p.source s)) := by
  obtain ⟨l,v⟩ := screen h
  rw [one] at v
  have z := Tap.flip l v
  have e : toggle (shift (p.cut x) 18) 6=shift (toggle (p.cut x) 24) 18 := by
    funext j
    simp only [shift,toggle,show (j+18=24)=(j=6) by apply propext;omega]
  rwa [e,join] at z

theorem command (h : Held x (p.make y) s) (one : p.number.hi=1) (m : Tap.Literal) :
    Held (run (Tap.install (p.cut x) 18 m) 39) y (Tap.answer m (p.source s)) := by
  obtain ⟨l,v⟩ := screen h
  rw [one] at v
  have z := Tap.select l v m
  have e : Tap.install (shift (p.cut x) 18) 0 m=shift (Tap.install (p.cut x) 18 m) 18 := by
    funext j
    simp only [shift,Tap.install,show (j+18-18-1)=(j-0-1) by omega,
      show (18+1≤j+18 ∧ j+18<18+4)=(0+1≤j ∧ j<0+4) by apply propext;omega]
  rwa [e,join] at z

theorem choose (h : Held x (p.make y) s) (one : p.number.hi=1) (r : State) :
    Held (run (Tap.install (p.cut x) 18 (Tap.override r)) 39) y r := by
  have z := command h one (Tap.override r)
  rwa [Tap.choose] at z

theorem exterior_command (x : Row) (m : Tap.Literal) (j : Int) (outside : j<19 ∨ 21<j) :
    Tap.install x 18 m j=x j := if_neg (by omega)

theorem reissue {p : Stream} {i : Nat} (h : Ready p i x s) (one : (p i).number.hi=1)
    (r : State) :
    let z := run (Tap.install ((p i).cut x) 18 (Tap.override r)) 39
    Ready p (i+1) z r ∧ (p (i+1)).Trace z r := by
  have f : Ready p (i+1) _ r := choose h.prepared one r
  exact ⟨f,f.step.1⟩

end Rule30.Two.Feedback.Five.Written.Pass
