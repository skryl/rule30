import Rule30.LampStopCarrier29PairTwistRun
import Rule30.LampStopCarrier29PairBoard

/-! A fresh bit chooses the order of charge and toggle. Every pair returns a retained marker and a signed update. -/
namespace Rule30.LampStop.Carrier29.Pair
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

namespace Twist
abbrev Piece := Option Op

def width : Piece → Nat
  | none => 763
  | some o => o.span

def offsetBy : Piece → Nat
  | none => 7
  | some o => o.shift

def raw : Piece → Nat → Nat
  | none => word
  | some o => o.word

def SetAt (x : Row) (n p : Nat) (c : Piece) :=
  ∀j : Nat,j<width c → x (-↑(n+j:Nat))=(raw c p).testBit j

def Tape (x : Row) (n p : Nat) : List Piece → Prop
  | [] => True
  | c::v => SetAt x n p c ∧ Tape x (n+width c) (p+offsetBy c) v

def half : Bool → List Piece
  | true => [some .use,none]
  | false => [none,some .use]

def charge (b d : Bool) := (b == d).toNat

abbrev Command := Bool × Bool

def pair (c : Command) := half c.1 ++ half c.2

def extra (b : Bool) (c : Command) := charge b c.1+charge (!b) c.2

def changeBy (b : Bool) (c : Command) : Int :=
  if b then (c.1.toNat:Int)-c.2.toNat else (c.2.toNat:Int)-c.1.toNat

theorem balanced (b : Bool) (c : Command) : (extra b c:Int)=1+changeBy b c := by
  rcases c with ⟨d,e⟩
  cases b <;> cases d <;> cases e <;> rfl

variable {x : Row} {n p t : Nat} {v : List Piece} {b d : Bool} {c : Command}

theorem carry (h : Signal x n p t (some b)) (l : 2≤n) (g : Tape x n p (half d++v)) :
    Signal x (n+1244) (p+11) (t+917+29*charge b d) (some (!b)) ∧
    Tape x (n+1244) (p+11) v := by
  cases d
  · obtain ⟨s,f,w⟩ := g
    have u := useBit (turn h l s) (by omega) f
    rw [show t+917+29*charge b false=t+573+(344+29*(!b).toNat) by
          cases b <;> simp [charge] <;> omega]
    exact ⟨u,w⟩
  obtain ⟨s,f,w⟩ := g
  have u := turn (useBit h l s) (by omega) f
  rw [show t+917+29*charge b true=t+(344+29*b.toNat)+573 by
        cases b <;> simp [charge] <;> omega]
  exact ⟨u,w⟩

theorem update (h : Signal x n p t (some b)) (l : 2≤n) (g : Tape x n p (pair c++v)) :
    Signal x (n+2488) (p+22) (t+1834+29*extra b c) (some b) ∧
    Tape x (n+2488) (p+22) v := by
  rw [pair,List.append_assoc] at g
  obtain ⟨i,a⟩ := carry h l g
  have u := carry i (by omega) a
  rw [Bool.not_not,show t+917+29*charge b c.1+917+29*charge (!b) c.2=
    t+1834+29*extra b c by unfold extra;omega] at u
  exact u

def lines : List Command → List Piece
  | [] => []
  | c::w => pair c ++ lines w

def added (b : Bool) : List Command → Nat
  | [] => 0
  | c::w => extra b c+added b w

def balance (b : Bool) : List Command → Int
  | [] => 0
  | c::w => changeBy b c+balance b w

theorem score (b : Bool) (w : List Command) : (added b w:Int)=w.length+balance b w := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    rw [added,balance,List.length_cons]
    have := balanced b c
    omega

theorem runLines (w : List Command) (h : Signal x n p t (some b)) (l : 2≤n)
    (g : Tape x n p (lines w++v)) :
    Signal x (n+2488*w.length) (p+22*w.length) (t+1834*w.length+29*added b w) (some b) ∧
    Tape x (n+2488*w.length) (p+22*w.length) v := by
  induction w generalizing n p t with
  | nil => simpa [added] using And.intro h g
  | cons c w ih =>
    rw [lines,List.append_assoc] at g
    obtain ⟨s,f⟩ := update h l g
    rw [List.length_cons,show n+2488*(w.length+1)=n+2488+2488*w.length by omega,
      show p+22*(w.length+1)=p+22+22*w.length by omega,added,
      show t+1834*(w.length+1)+29*(extra b c+added b w)=
        t+1834+29*extra b c+1834*w.length+29*added b w by omega]
    exact ih s (by omega) f

end Twist
end Rule30.LampStop.Carrier29.Pair
