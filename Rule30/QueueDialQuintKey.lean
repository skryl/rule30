import Rule30.PentaDriveGlyph
import Rule30.TwoFeedbackFiveSplice
import Rule30.PulseCycle

/-! A physical tick-11 bit reads and writes the first component of a two-bit register. Its complement is tested by a single-cell intervention. -/
namespace Rule30.Penta.Dial.Quint
open Rule30.Two.Feedback
open Five (Live Held packet act eval)
open Print (stepBy)
open Routing Routing.Op
open Control hiding Word Live
set_option maxRecDepth 5200
set_option maxHeartbeats 260000
set_option Elab.async false
variable {x y : Row} {a b c : Bool} {u v w : List Bool}

open Packet Stride Plan.Packed

def encode (a b : Bool) : Digit :=
  if a then (if b then 0 else 1) else (if b then 4 else 2)

def word (a b : Bool) := Drive.beginBits false (encode a b)
def touched (a b : Bool) := evolve (word a b) 11 ^^^ (1 <<< 7)
def plans (a b : Bool) : Dense.Steps :=
  if a then
    if b then [(11,"33311"),(7,"11"),(6,"31333"),(9,"31333")]
    else [(12,"11333"),(8,"11"),(9,"13333"),(10,"13333")]
  else
    if b then [(12,"31313"),(8,"11"),(9,"13333"),(8,"13333")]
    else [(12,"11333"),(8,"11"),(8,"13333"),(8,"13333")]

def valid (a b : Bool) : Dense.Steps → Bool
  | (m,p)::(n,q)::ps =>
    let l := Stride.parse p
    let r := Stride.parse q
    let f := evolve (word a b) 11
    let d := touched a b
    (elapsed l == 11) && checkSteps f m 27 (word a b) l &&
    decide (7<m) && (f.testBit 7 == a) &&
    (elapsed r == 2) && checkSteps (evolve d 2) n m d r &&
    Five.check (Five.act false (encode (!a) b)) Drive.tail ps n (evolve d 2)
  | _ => false

theorem checked (a b : Bool) : valid a b (plans a b)=true := by decide +revert +kernel

def write (x : Row) := Recurrent.toggle (run x 11) (-1)
def resume (x : Row) : Row := fun i => run (write x) 2 (i-6)
def alternative (x : Row) := Recurrent.frame (resume x) 2

private theorem west (h : Live x (false::v) y (encode a b)) :
    LeftEq (resume x) (Dense.load Drive.tail (Five.load v y)) := by
  have g : LeftEq x ((Dense.cmd (Five.code false)).load
      (Dense.load Drive.tail (Five.load v y))) := h.base
  obtain ⟨_,k⟩ := readied (Dense.shielded (q:=Five.code false) (by decide +kernel)) g
  intro i l
  have p := k i l
  change run x 13 (i+13-19)=_ at p
  rw [show 13=11+2 from rfl,run_add,show i+13-19=i-6 by omega] at p
  rw [resume,←p]
  apply light_cone
  intro j _ e
  rw [write,Recurrent.toggle,if_neg (by omega)]

private theorem contact {ps : Dense.Steps} (h : Live x (false::v) y (encode a b))
    (p : valid a b ps=true) :
    run x 11 (-1)=a ∧ Live (alternative x) v y (Five.act false (encode (!a) b)) := by
  match ps with
  | [] => contradiction
  | [_] => contradiction
  | (m,d)::(n,e)::qs =>
    simp only [valid,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at p
    obtain ⟨⟨⟨⟨⟨⟨p1,p2⟩,p3⟩,p4⟩,p5⟩,p6⟩,p7⟩ := p
    have f := Stride.sound (Drive.contact h).1 p2
    rw [p1] at f
    have z := Recurrent.changed f 7
    have g : Has (write x) (-8) m (touched a b) := z
    have k := Stride.sound g p6
    rw [p5] at k
    have t : Has (resume x) 0 n (evolve (touched a b) 2) := by
      intro i l
      rw [k i l,resume]
      congr 1 <;> omega
    exact ⟨(f 7 p3).symm.trans p4,
      Five.run_all (qs:=Drive.tail) (ps:=qs) (by decide +kernel) (west h) t p7⟩

theorem key (h : Live x (false::v) y (encode a b)) :
    run x 11 (-1)=a ∧ Live (alternative x) v y (Five.act false (encode (!a) b)) :=
  contact h (checked a b)

end Rule30.Penta.Dial.Quint
