import Rule30.LampStopCarrier29RimReturnLive
import Rule30.LampStopCarrier29RimReturnLoop

/-! One generated cell inside the return plate is causally decisive. Replacing
that cell only, without changing any later operand, selects the opposite bank. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

namespace Return.Tap
open Rearm (West preload prep Machine)
variable {x : Row} {n k : Nat} {s : RingScan.Tape} {a : List Pair.Twist.Command}

def flip (x : Row) (n k : Nat) := Quad.Pulse.Beat.Toggle.Meet.force
  (frame x 239) (n+307) (!decide (k≠1))

theorem retained (a : Shows x (n+307) (middle k)) :
    Shows (flip x n k) (n+307) ((middle k).drop 239) := by
  have e (r : Int) (h : -↑(n+307:Nat)+1≤r) : flip x n k r=frame x 239 r := by
    rw [flip,Quad.Pulse.Beat.Toggle.Meet.force,if_neg (by omega)]
  intro t l
  rw [List.length_drop] at l
  have u := a (239+t) (by omega)
  rw [Quad.Pulse.Beat.Toggle.trit,Ruler.add] at u
  rw [List.getElem_drop,Quad.Pulse.Beat.Toggle.trit,
    Ruler.same e t _ (by omega),Ruler.same e t _ (by omega)]
  exact u

theorem changedWest (l : 2≤n) (a : Shows x n (argument k)) (h : West x n=plate s) :
    West (flip x n k) (n+307)=prep (changed k) 185 (train.drop 239) s := by
  have d := ahead l a h
  have g := stages (pressure l a h) h (Nat.le_refl 239)
  funext i
  change flip x n k (-↑(n+307+i:Nat))=_
  rw [flip,Quad.Pulse.Beat.Toggle.Meet.force,prep,Rec.concat]
  by_cases v : i<185
  · rw [if_pos v,changed,Nat.testBit_mod_two_pow,decide_eq_true v,Bool.true_and,
      Nat.testBit_xor,show 1=2^0 by rfl,Nat.testBit_two_pow]
    by_cases q : i=0
    · subst i
      rw [if_pos rfl,value];simp
    rw [if_neg (by omega),g _ v,decide_eq_false (by omega : 0≠i),Bool.xor_false]
  rw [if_neg v,if_neg (by omega)]
  have z := congrFun d (i-185)
  change frame x 239 (-↑(n+492+(i-185):Nat))=_ at z
  rw [show n+492+(i-185)=n+307+i by omega] at z
  exact z

def override (x : Row) (n k : Nat) := Quad.Pulse.Beat.Toggle.Meet.force
  (frame x 4125) (n+5717) (!decide (k≠1))

theorem diverted (h : Machine x n k (transfer s)) :
    Pair.Signal (frame (override x n k) 136) (n+5902) 0 0 (some (!decide (k≠1))) ∧
    West (frame (override x n k) 136) (n+5902)=s := by
  obtain ⟨a,f⟩ := loaded (s:=plate s) h
  obtain ⟨u,d⟩ := Rearm.section_run (by omega) (retained (pressure (by omega) a f))
    (changedWest (by omega) a f) ⟨_,onward k⟩
  rw [show (train.drop 239).length=136 by decide,flip,←Ruler.add] at u d
  exact ⟨⟨rfl,by omega,by rw [Ruler.origin];exact u⟩,d⟩

theorem selected (h : Machine x n k (place a s)) :
    frame x 4125 (-↑(n+5717:Nat))=decide (k≠1) ∧
    Machine (frame (override x n k) (elapsed a-4125)) (n+span a)
      (code (tally (!decide (k≠1)) a)) s := by
  obtain ⟨g,d⟩ := diverted (s:=body a s) h
  have e := runBank (by omega) g d
  rw [←Ruler.add,show 136+(632+2839*a.length)=elapsed a-4125 by unfold elapsed;omega,
    show n+5902+(914+3918*a.length)=n+span a by unfold span;omega] at e
  exact ⟨control (s:=body a s) h,e⟩

end Return.Tap
end Rule30.LampStop.Carrier29.Rim
