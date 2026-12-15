import Rule30.DoubleTapeThreeCycle
import Rule30.TwoFiveWrittenTap

/-!
A fixed physical intervention on the newly written leading digit.
Address 84 is independent of all device lengths and counter widths.
The unchanged future controller sees the other digit result.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Debit
open Two.Feedback Routing.Op
open Five.Written (Operand)
open Recurrent (toggle)
set_option Elab.async false
set_option maxRecDepth 4000

def cut (p : Debit) (x : Row) := run x (p.period-612)
def source (p : Debit) (q : State) := p.number.carry (p.choose q)

theorem address (p : Debit) (x : Row) :
    p.number.returnRow (p.launch x)=shift (p.cut x) 78 := by
  have e (u : Operand) (z : Row) :
      u.returnRow z=Five.Guarded.after z u.debit.ticks u.debit.cells := rfl
  rw [e,launch,issued,Five.Written.Pass.issued_at,decided,Cards.recurrent_after,Cards.port.at39]
  simp only [Five.Guarded.after_after,←Nat.add_assoc]
  obtain ⟨t,w⟩ := p.costs
  funext i
  rw [Five.Guarded.after,shift,shift,Ruler.frame,cut]
  congr 1 <;> omega

variable {x y : Row} {p : Debit} {q : State}

theorem screen (l : Down x (p.make y)) (h : Mode x q) :
    LeftEq (shift (p.cut x) 78) (Five.Written.Packet.load (Cards.route p.dispatch y)) ∧
    Rule30.Packet.Has (shift (p.cut x) 78) 0 9 (Five.Written.Packet.bits p.number.hi (p.source q)) := by
  obtain ⟨_,_,b,e,g,u⟩ := released l h
  rw [←p.address,source,←b,←e]
  refine ⟨?_,(send l h).1.arithmetic.leading⟩
  have a := Five.Rearm.tile.send (x:=p.launch x) (d:=p.number.debit)
    (y:=Five.Written.Packet.load (Cards.route p.dispatch y)) u g
  rw [Five.Rearm.shift_next] at a
  exact a.2.1

theorem sites (l : Down x (p.make y)) (h : Mode x q) (one : p.number.hi=1) :
    p.cut x 78=false ∧ p.cut x 81=false ∧
      p.cut x 84=(!p.source q) ∧ p.cut x 85=p.source q := by
  have v := (screen l h).2
  rw [one] at v
  refine ⟨(v 0 (by decide)).symm.trans ?_,(v 3 (by decide)).symm.trans ?_,
    (v 6 (by decide)).symm.trans ?_,(v 7 (by decide)).symm.trans ?_⟩ <;>
    cases p.source q <;> decide

private theorem combine (x : Row) :
    Five.Guarded.after (Recurrent.frame (shift x 78) 3) 573 633=run x 612 := by
  rw [Cards.recurrent_after,Five.Guarded.after_after]
  funext i
  rw [Five.Guarded.after,shift,move,shift,Ruler.frame]
  congr 1 <;> omega

theorem sensitive (l : Down x (p.make y)) (h : Mode x q) (one : p.number.hi=1) :
    let z := run (toggle (p.cut x) 84) 612
    Down z y ∧ Mode z (p.dispatch (Five.Written.Packet.result 1 (!p.source q))) := by
  obtain ⟨f,v⟩ := screen l h
  rw [one] at v
  have a := Five.Written.Tap.flip f v
  have b := Cards.decode (f:=p.dispatch) a
  have e : toggle (shift (p.cut x) 78) 6=shift (toggle (p.cut x) 84) 78 := by
    funext j
    simp only [shift,toggle,show (j+78=84)=(j=6) by apply propext;omega]
  rwa [e,combine] at b

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Debit
