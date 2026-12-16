import Rule30.QueueDialBatonDrum

/-! The first on/off pair of a genuine emitted child. In phases zero and four changing that one on cell interchanges the outgoing phases. -/
namespace Rule30.Penta.Dial.Baton
open Rule30.Two.Feedback
open Five (Live Held packet act eval)
open Five.Dwell (profile)
open HiddenTile.Ivy.Fifo (Word)
open Print (stepBy pulse)
open Rail (Slot Frame Pair dual)
open Cord (Ready)
set_option maxRecDepth 5200
set_option maxHeartbeats 260000
set_option Elab.async false
variable {x y : Row} {s r a : Digit} {b : Bool} {u v w : Word} {P A B : Tape}
open Routing Routing.Op
open Control hiding Word Live

def begin := idle++Print.move 4
def rest (P : Tape) := [false,false,true,true]++
  (Print.gate true++(Print.gate true++(Print.gate true++Print.gate true)))++
  Print.move 1++(Print.glyph false 0++(Print.move 0++(Print.glyph false 0++
    (Print.move 0++Print.ribbon false P))))
def sender (P A : Tape) := width P A+123
def tail (P B : Tape) := rest P++body P B

theorem decompose (P : Tape) : job P (some 0)=begin++false::rest P := by rfl

theorem preLength : begin.length=123 := by decide
theorem preValue (s : Digit) : Five.eval begin s=s+4 := by
  rw [begin,Five.compose,idleValue,Print.moveValue]

theorem output (P : Tape) (s : Digit) :
    Five.eval (rest P) (Five.act false (s+4))=s := by
  have e := jobValue P (some 0) s
  rw [decompose,Five.compose,preValue,Five.eval,
    show Rail.after s (some 0)=s from (by decide : ∀i:Digit,Rail.after i (some 0)=i) s] at e
  exact e

theorem complement (b : Bool) :
    Drive.other false (state b+4)=Five.act false (state (!b)+4) := by
  cases b <;> decide

theorem remaining (P B : Tape) (h : settled P B) (s : Digit) :
    Five.eval (tail P B) (Five.act false (s+4))=s := by
  rw [tail,Five.compose,output,bodyValue,h]

theorem exposure (P A B : Tape) :
    Live (stepBy (board P (A++0::B)) (sender P A))
      (false::tail P B) entrance (entering P A+4) := by
  have f := firstJob P A B 0
  rw [decompose,List.append_assoc,List.cons_append] at f
  have g := f.execute
  rw [preLength,preValue] at g
  rw [sender,Print.split]
  exact g

theorem trueSource (P A B : Tape) :
    let x := board P (A++0::B)
    let q := stepBy x (width P A+115)
    Rail.output P q=(produced P A 0).map Rail.frame ∧
    Rail.band x (sender P A)=Rail.frame (some (entering P A)) := by
  have f := firstJob P A B 0
  rw [job,List.append_assoc] at f
  have y := f.execute
  rw [show idle.length=115 by decide,idleValue] at y
  intro x q
  have a : Rail.output P q=(produced P A 0).map Rail.frame := by
    unfold q
    rw [Print.split]
    exact Rail.single y
  have b := congrArg (fun w : List Frame => w.head?) a
  change some (Rail.band q 8)=some (Rail.frame (some (entering P A))) at b
  refine ⟨a,?_⟩
  rw [show sender P A=width P A+115+8 by unfold sender;omega,Rail.band_add]
  exact Option.some.inj b

theorem raw (P A B : Tape) (b : Bool) (s₀ : entering P A=state b) :
    late (board P (A++0::B)) (sender P A)=dual b := by
  have f := (trueSource P A B).2
  have g := congrArg (fun t : Frame => Rail.pair t 0) f
  rw [s₀] at g
  rw [←physical]
  change Rail.tap _ _=Rail.pair (Rail.frame (some (state b))) 0 at g
  rw [g]
  cases b <;> rfl

theorem total (P A B : Tape) : sender P A+1+(tail P B).length=width P (A++0::B) := by
  have e := programLength P (A++0::B)
  rw [split,decompose,List.length_append,List.length_append,List.length_append,
    programLength,preLength,List.length_cons] at e
  unfold sender tail
  rw [List.length_append];omega

end Rule30.Penta.Dial.Baton
