import Rule30.LampStopCarrier29PairSense

/-! Turn a previous count into a marker at one fixed date, then use it with arbitrarily many fresh controls. -/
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

namespace Twist.Sense
open Rearm (carrier incoming West Machine preload)
open Rearm.Select (Word)
variable {x : Row} {n p k : Nat} {s : RingScan.Tape}

theorem entry (b : Bool) : ∃cs,
    Field.Pair.Prime.parts (incoming b) (first++middle b) cs 94 head=true := by
  cases b
  · exact ⟨_,enterLow⟩
  exact ⟨_,enterHigh⟩

theorem switch (b : Bool) : ∃cs,
    Field.Pair.Prime.parts (middle b) (rest++flag b) cs 258 tail=true := by
  cases b
  · exact ⟨_,routeLow⟩
  exact ⟨_,routeHigh⟩

theorem reached (h : Machine x n k (program s)) :
    Signal (frame x 258) (n+352) 0 0 (some (decide (0<k))) ∧ West (frame x 258) (n+352)=s := by
  have l := h.space
  obtain ⟨a,d⟩ := Rearm.section_run l (Rearm.inspect h.live) h.west (entry _)
  obtain ⟨b,u⟩ := Rearm.section_run (by omega) a d (switch _)
  rw [←Ruler.add,show first.length+rest.length=258 by rfl] at b u
  exact ⟨⟨rfl,by omega,by rw [Ruler.origin];exact b⟩,u⟩

def place : List Piece → Nat → RingScan.Tape → RingScan.Tape
  | [],_,s => s
  | c::v,p,s => Rec.concat (raw c p).testBit (width c) (place v (p+offsetBy c) s)

theorem fitted {v : List Piece} (g : West x n=place v p s) :
    Tape x n p v ∧ West x (n+extent v)=s := by
  induction v generalizing n p with
  | nil => exact ⟨trivial,g⟩
  | cons c v ih =>
    have a : West x (n+width c)=place v (p+offsetBy c) s := by
      rw [show West x (n+width c)=drop (West x n) (width c) by
        funext j
        simp [West,drop,Nat.add_assoc],g,place,Rec.tail]
    obtain ⟨d,f⟩ := ih a
    rw [extent,←Nat.add_assoc]
    refine ⟨⟨?_,d⟩,f⟩
    intro j l
    change West x n j=(raw c p).testBit j
    rw [g,place,Rec.concat,if_pos l]

def path (w : List Command) := lines w++[some .release]

theorem extent_path (w : List Command) : extent (path w)=199+2488*w.length := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    have e : extent (path (c::w))=2488+extent (path w) := by
      rw [path,lines,List.append_assoc]
      rcases c with ⟨a,b⟩
      cases a <;> cases b <;>
        simp [pair,half,path,extent,width,Op.span] <;> omega
    rw [e,ih,List.length_cons]
    omega

def shiftBy (w : List Command) := 22*w.length+1
def untilRelease (w : List Command) := 1834*w.length+144

def payload (w : List Command) (s : RingScan.Tape) :=
  place (path w) 0 (preload (carrier (shiftBy w) (untilRelease w)) s)

theorem complete {b : Bool} (w : List Command)
    (l : 2≤n) (h : Signal x n 0 0 (some b)) (d : West x n=payload w s) :
    Machine (frame x (untilRelease w)) (n+(199+2488*w.length)) (added b w) s := by
  unfold payload at d
  obtain ⟨v,g⟩ := fitted d
  rw [extent_path] at g
  obtain ⟨f,q,_⟩ := runLines w h l v
  have a := Pair.release f (by omega) q
  rw [show n+2488*w.length+199=n+(199+2488*w.length) by omega,
    show 0+22*w.length+1=shiftBy w by unfold shiftBy;omega,
    show 0+1834*w.length+29*added b w+144=untilRelease w+29*added b w by
      unfold untilRelease;omega] at a
  exact Rearm.common (by omega) a g

def branch (w : List Command) : Rearm.Select.Word where
  size := 551+2488*w.length
  time := 402+1834*w.length
  action k := added (decide (0<k)) w
  install s := program (payload w s)
  run h := by
    obtain ⟨b,d⟩ := reached h
    have a := complete w (by omega) b d
    rw [←Ruler.add,show 258+untilRelease w=402+1834*w.length by unfold untilRelease;omega,
        show ∀m:Nat,m+352+(199+2488*w.length)=m+(551+2488*w.length) by omega] at a
    exact a

end Twist.Sense
end Rule30.LampStop.Carrier29.Pair
