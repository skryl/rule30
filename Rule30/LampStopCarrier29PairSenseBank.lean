import Rule30.LampStopCarrier29PairSenseRun

/-! A generated sign chooses one of two arbitrary popcounts. One new count, with identical physical size and nominal time in both cases. -/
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
open Rearm (carrier Machine preload)
open Rearm.Select (basic)

def choose (b : Bool) (c : Command) := if b then c.1 else c.2

def result (b : Bool) (w : List Command) := (w.map (choose b)).count true

def both : List Command → Nat
  | [] => 0
  | c::w => c.1.toNat+c.2.toNat+both w

theorem node (b : Bool) (c : Command) :
    extra b c+(c.1.toNat+c.2.toNat)=1+2*(choose b c).toNat := by
  rcases c with ⟨x,y⟩
  cases b <;> cases x <;> cases y <;> rfl

theorem equalizer (b : Bool) (w : List Command) :
    added b w+both w=w.length+2*result b w := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    have h := node b c
    have e : result b (c::w)=(choose b c).toNat+result b w := by
      unfold result
      rw [List.map_cons,List.count_cons]
      cases choose b c <;> simp <;> omega
    rw [added,both,e,List.length_cons]
    omega

def adjustment : List Command → Rearm.Select.Word
  | [] => Rearm.Select.empty
  | c::w => Rearm.Select.join (basic (.add c.1))
    (Rearm.Select.join (basic (.add c.2)) (adjustment w))

theorem size (w : List Command) :
    (adjustment w).size=1430*w.length ∧ (adjustment w).time=976*w.length := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons c w ih =>
    simp only [adjustment,Rearm.Select.join,basic,Rearm.Op.span,Rearm.Op.ticks,
      ih.1,ih.2,List.length_cons]
    constructor <;> omega

theorem action (w : List Command) (k : Nat) : (adjustment w).action k=k+both w := by
  induction w generalizing k with
  | nil => rfl
  | cons c w ih =>
    simp only [adjustment,Rearm.Select.join,basic,Rearm.Op.act,ih,both]
    omega

def joined (w : List Command) := Rearm.Select.join (branch w) (adjustment w)
def setup (w : List Command) (s : RingScan.Tape) :=
  (joined w).install (preload (carrier 0 (29*w.length)) s)

def address (w : List Command) := 551+3918*w.length
def ticks (w : List Command) := 402+2839*w.length

theorem run {x : Row} {n k : Nat} {s : RingScan.Tape} (w : List Command)
    (h : Machine x n k (setup w s)) :
    Machine (frame x (ticks w)) (n+address w) (2*result (decide (0<k)) w) s := by
  have a := (joined w).run (s:=preload (carrier 0 (29*w.length)) s) h
  have e : (joined w).size=address w := by
    simp only [joined,Rearm.Select.join,branch,address,(size w).1]
    omega
  have f : (joined w).time+29*w.length=ticks w := by
    simp only [joined,Rearm.Select.join,branch,ticks,(size w).2]
    omega
  have g : (joined w).action k=w.length+2*result (decide (0<k)) w := by
    simp only [joined,Rearm.Select.join,branch,action,equalizer]
  rw [e,g] at a
  have v := a.live
  rw [Nat.mul_add] at v
  have z := Rearm.common a.space v a.west
  rw [←Ruler.add,f] at z
  exact z

def bank (w : List Command) : Rearm.Select.Word where
  size := address w
  time := ticks w
  action k := 2*result (decide (0<k)) w
  install := setup w
  run := run w

theorem value (w : List Command) (k : Nat) :
    (bank w).action k =
      if k=0 then 2*(w.map Prod.snd).count true else 2*(w.map Prod.fst).count true := by
  by_cases h : k=0
  · simp [h,bank,result,choose];rfl
  simp [h,bank,result,choose,show 0<k by omega];rfl

end Twist.Sense
end Rule30.LampStop.Carrier29.Pair
