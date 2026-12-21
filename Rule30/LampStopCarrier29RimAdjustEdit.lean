import Rule30.LampStopCarrier29RimAdjustLive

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

namespace Adjust.Trigger.Tap
open Rearm (West preload prep Machine)
variable {x : Row} {n k : Nat} {s : RingScan.Tape} {a : List Pair.Twist.Command}

def flip (x : Row) (n k : Nat) := Quad.Pulse.Beat.Toggle.Meet.force
  (frame x 222) (n+277) (!decide (k<2))

theorem retained (a : Shows x (n+277) (middle k)) :
    Shows (flip x n k) (n+277) ((middle k).drop 222) := by
  have e (r : Int) (h : -↑(n+277:Nat)+1≤r) : flip x n k r=frame x 222 r := by
    rw [flip,Quad.Pulse.Beat.Toggle.Meet.force,if_neg (by omega)]
  intro t l
  rw [List.length_drop] at l
  have u := a (222+t) (by omega)
  rw [Quad.Pulse.Beat.Toggle.trit,Ruler.add] at u
  rw [List.getElem_drop,Quad.Pulse.Beat.Toggle.trit,
    Ruler.same e t _ (by omega),Ruler.same e t _ (by omega)]
  exact u

theorem changedWest (l : 2≤n) (a : Shows x n (Return.argument k)) (h : West x n=plate s) :
    West (flip x n k) (n+277)=prep (changed k) 204 (train.drop 222) s := by
  have d := ahead l a h
  have g := stages (pressure l a h) h (Nat.le_refl 222)
  funext i
  change flip x n k (-↑(n+277+i:Nat))=_
  rw [flip,Quad.Pulse.Beat.Toggle.Meet.force,prep,Rec.concat]
  by_cases v : i<204
  · rw [if_pos v,changed,Nat.testBit_mod_two_pow,decide_eq_true v,Bool.true_and,
      Nat.testBit_xor,show 1=2^0 by rfl,Nat.testBit_two_pow]
    by_cases q : i=0
    · subst i
      rw [if_pos rfl,value];simp
    rw [if_neg (by omega),g _ v,decide_eq_false (by omega : 0≠i),Bool.xor_false]
  rw [if_neg v,if_neg (by omega)]
  have z := congrFun d (i-204)
  change frame x 222 (-↑(n+481+(i-204):Nat))=_ at z
  rw [show n+481+(i-204)=n+277+i by omega] at z
  exact z


variable {d : Bool}

def override (x : Row) (n k : Nat) (d : Bool) := Quad.Pulse.Beat.Toggle.Meet.force
  (frame x 5789) (n+8066) (!(test d k))

theorem diverted (h : Machine x n k (transfer d s)) :
    Pair.Signal (frame (override x n k d) 151) (n+8270) 0 0 (some (!(test d k))) ∧
    West (frame (override x n k d) 151) (n+8270)=s := by
  obtain ⟨a,f⟩ := loaded h
  obtain ⟨u,r⟩ := Rearm.section_run (by omega) (retained (pressure (by omega) a f))
    (changedWest (by omega) a f) ⟨_,onward (result d k)⟩
  rw [show (train.drop 222).length=151 by decide,flip,←Ruler.add,sameTest] at u r
  exact ⟨⟨rfl,by omega,by rw [Ruler.origin];exact u⟩,r⟩

theorem selected (h : Machine x n k (place d a s)) :
    frame x 5789 (-↑(n+8066:Nat))=test d k ∧
    Machine (frame (override x n k d) (elapsed a-5789)) (n+span a)
      (Return.code (Return.tally (!(test d k)) a)) s := by
  obtain ⟨g,f⟩ := diverted (s:=Return.body a s) h
  have e := Return.runBank (by omega) g f
  rw [←Ruler.add,show 151+(632+2839*a.length)=elapsed a-5789 by unfold elapsed;omega,
    show n+8270+(914+3918*a.length)=n+span a by unfold span;omega] at e
  exact ⟨control (s:=Return.body a s) h,e⟩

end Adjust.Trigger.Tap
end Rule30.LampStop.Carrier29.Rim
