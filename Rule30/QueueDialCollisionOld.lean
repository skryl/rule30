import Rule30.QueueDialCollisionGap

/-! Recover a pair of literal ones in the earlier generated 0110,
on the same orbit supplying the later raw rank. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Collision
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
open Flare.Focus.Path (state live plus)
open Binary (age elapsed)
open Tower.Sentry.Canal hiding first
open Repetition
set_option maxRecDepth 4096
open Copper.Atlas (bank extend)
open Copper.Dart (Ray)
local notation "dep" => Copper.Atlas.depth
local notation "dist" => Copper.Dart.distance

theorem strip (c : Ray) (b : Bool) (v : Word) (i : Int) (l : 0<i) (m : i<↑(dist c b)) :
    (bank c (b::v)).x (↑(dep c (b::v))-i)=false := by
  rw [bank,Copper.Atlas.depth,Copper.Atlas.prior _ _ _ (by omega)]
  change Copper.Dart.lane c b (0-↑(dist c b)+(↑(dist c b+dep (Copper.Atlas.extend c b) v)-i-↑(dep (Copper.Atlas.extend c b) v)))=false
  rw [Copper.Dart.lane,if_neg (by omega),if_neg (by omega)]

theorem foot (c : Ray) (b : Bool) (v : Word) :
    (bank c (b::false::v)).x (↑(dep c (b::false::v))-1)=false := by
  by_cases h : dist c b=1
  · rw [bank,Copper.Atlas.depth,h,show (↑(1+dep (Copper.Atlas.extend c b) (false::v)):Int)-1=
      ↑(dep (Copper.Atlas.extend c b) (false::v)) by omega]
    exact Copper.Atlas.digit _ _ _
  have := (Copper.Dart.range c b).1
  exact strip _ _ _ _ (by decide) (by omega)

variable (n : Nat) (b : Bool) (u : Nat)

def rest := List.replicate (late n-7) false
def right := anchor n b u+↑(width n b)+↑(early b)
def left := right n b u-3
def spot := right n b u-2

theorem rawTap (v w : Word) (a : Bool) (e : record n b=v++a::w) :
    let r := ↑(dep (bank sample v) (a::w))
    (clock n b u).tap (6+v.length)=anchor n b u+r ∧
    run (seed n b u) (early b) (anchor n b u+r+↑(early b))=a := by
  have z := Copper.Atlas.rank sample v w a
  rw [←e] at z
  let r : Int := ↑(dep (bank sample v) (a::w))
  have k : 0<r := by have := z.1;unfold r;omega
  refine ⟨position _ _ _ _ _ (Int.le_of_lt k) ?_,?_⟩
  · have m := z.2.2
    rw [show sample.period*2^v.length=period*2^(6+v.length) by rw [Nat.pow_add,←Nat.mul_assoc];rfl] at m
    exact Copper.GuardMeet.transfer m (fun _ l => upper _ _ _ (by omega))
  change frame (seed n b u) (early b) (anchor n b u+r)=a
  rw [old _ _ _ _ (by omega),show anchor n b u+r-anchor n b u=r by omega,bankRow,upper _ _ _ k]
  exact z.2.1

theorem taps :
    (clock n b u).tap 6+↑(early b)=right n b u ∧
    (clock n b u).tap 7+↑(early b)=left n b u ∧
    run (seed n b u) (early b) (right n b u)=b ∧ run (seed n b u) (early b) (left n b u)=b := by
  have z := rawTap n b u [] (b::rest n) b rfl
  have x := rawTap n b u [b] (rest n) b rfl
  have l : left n b u=anchor n b u+↑(dep (bank sample [b]) (b::rest n))+↑(early b) := by
    change anchor n b u+↑(dep sample (b::b::rest n))+↑(early b)-3=_
    rw [Copper.Atlas.depth,distance,bank,bank];omega
  rw [l]
  exact ⟨congrArg (fun x : Int => x+(↑(early b):Int)) z.1,congrArg (fun x : Int => x+(↑(early b):Int)) x.1,z.2,x.2⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Collision
