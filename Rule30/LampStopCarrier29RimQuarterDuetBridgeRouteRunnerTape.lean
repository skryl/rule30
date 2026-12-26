import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunner

/-! Instruction lists installed directly on the initial row.
Length and initial phase depend on instruction types, never on the running state. -/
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
set_option maxHeartbeats 110000000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
open Rearm (West)

def wire : List Op → Nat → RingScan.Tape → RingScan.Tape
  | [],_,s => s
  | d::u,p,s => Rec.concat (d.word p).testBit d.span (wire u (p+d.shift) s)

def rays : List Op → Nat
  | [] => 0
  | d::u => d.span+rays u

def ticks : List Op → Nat
  | [] => 0
  | d::u => d.base+ticks u

def phases : List Op → Nat
  | [] => 0
  | d::u => d.shift+phases u

def eval : List Op → Bool → Bool
  | [],a => a
  | d::u,a => eval u (d.output a)

def cost : List Op → Bool → Nat
  | [],_ => 0
  | d::u,a => d.add a+cost u (d.output a)

variable {x : Row} {s r : RingScan.Tape} {n p q i t : Nat} {a : Bool} {u : List Op}

theorem samePhase (e : p%29=q%29) : wire u p s=wire u q s := by
  induction u generalizing p q with
  | nil => rfl
  | cons d u ih =>
    have : d.word p=d.word q := by
      cases d <;> simp only [Op.word,command,Pair.Op.word,e]
    rw [wire,wire,this,ih (p:=p+d.shift) (q:=q+d.shift) (by omega)]

theorem headBits (l : i<rays u) : wire u p s i=wire u p r i := by
  induction u generalizing p i with
  | nil => simp [rays] at l
  | cons d u ih =>
    rw [rays] at l
    rw [wire,wire,Rec.concat,Rec.concat]
    split
    · rfl
    · apply ih;omega

theorem tailBits (l : rays u≤i) : wire u p s i=s (i-rays u) := by
  induction u generalizing p i with
  | nil => rfl
  | cons d u ih =>
    rw [rays] at l ⊢
    rw [wire,Rec.concat,if_neg (by omega),ih (by omega),Nat.sub_sub]

theorem cross (l : 2≤n) (f : Pair.Signal x n p t (some a)) (w : West x n=wire u p s) :
    Pair.Signal x (n+rays u) (p+phases u) (t+ticks u+29*cost u a) (some (eval u a)) ∧
    West x (n+rays u)=s := by
  induction u generalizing n t p a with
  | nil => exact ⟨f,w⟩
  | cons d u ih =>
    rw [wire] at w
    obtain ⟨b,y⟩ := cut w
    have h := ih (by omega) (runOp d l f b) y
    rw [rays,phases,ticks,cost,eval,←Nat.add_assoc,←Nat.add_assoc p,
      show t+(d.base+ticks u)+29*(d.add a+cost u (d.output a))=
        t+d.base+29*d.add a+ticks u+29*cost u (d.output a) by omega]
    exact h

theorem neutral (l : 2≤n) (f : Pair.Signal x n p t (some a)) (w : West x n=wire u p s)
    (e : phases u%29=0) :
    Pair.Signal x (n+rays u) p (t+ticks u+29*cost u a) (some (eval u a)) ∧
    West x (n+rays u)=s := by
  obtain ⟨g,k⟩ := cross l f w
  exact ⟨normalized g (by omega),k⟩

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
