import Rule30.BobbinRelayRailTwentyThreeParallelFieldFencePulse

/-!
One finite inequality per tile. Ray r is at ordinary site t-r.
The line 27(r-16) = 40t+206 moves west 13 sites per 27 ticks.
The certificate covers the entire half-plane on its western side.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Fence
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x y s : Tape} {n i j k t r l m h : Nat} {u v z : Trace} {w p : List Bool} {a b c : Bool}

def credit (n h : Nat) : Int := 27*(↑n-16)-480*↑h

def bound (q : Int) (t : Nat) : Nat := ((206+40*↑t-q+26).toNat)/27

def previous (u : Trace) (b : Bool) (t : Nat) :=
  if t<12 then forecast beat (raw b) t else forecast u (raw b) (t-12)

def compare (u : Trace) (b : Bool) (q : Int) (m t : Nat) : Bool :=
  let j := bound q t
  if m≤j then true else
    decide (2*t≤2*u.length+j) &&
    decide ((forecast u (raw b) t ^^^ previous u b t) % 2^m < 2^j)

def covered (u : Trace) (b : Bool) (q : Int) (m : Nat) : Bool :=
  decide (q≤522) && (List.range 21).all (compare u b q m)

def good (u : Trace) (b : Bool) (q : Int) := covered u b q (extent b)

theorem pass {q : Int} (p : covered u b q m=true) (e : r<m) (f : m≤extent b)
    (l : 206+40*(↑t:Int)≤q+27*↑r) :
    2*t≤2*u.length+r ∧
    (forecast u (raw b) t).testBit r=(previous u b t).testBit r := by
  rw [covered,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at p
  have a : extent b≤20 := by cases b <;> decide
  have h : bound q t≤r := by unfold bound;omega
  have f := p.2 t (List.mem_range.mpr (by omega))
  rw [compare,if_neg (by omega),Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at f
  refine ⟨by omega,?_⟩
  have g : ((forecast u (raw b) t ^^^ previous u b t) % 2^m).testBit r=false := by
    conv => lhs;lhs;rw [←Nat.mod_eq_of_lt f.2]
    rw [Nat.testBit_mod_two_pow,decide_eq_false (by omega)];rfl
  rw [Nat.testBit_mod_two_pow,decide_eq_true e,Bool.true_and,Nat.testBit_xor] at g
  exact (by decide : ∀x y : Bool,(x ^^ y)=false → x=y) _ _ g

def Quiet (x : Tape) (n h : Nat) :=
  ∀t r : Nat, r<h → 40*(t+12)+638≤27*(n+r) → Echo x t (n+r)

theorem partialTile {q : Int} (p : covered u b q k=true) (full : k≤extent b)
    (a : Distance x n h) (f : Mark (steps x (12*h)) n u)
    (d : drop x n=prefixTape [b] s) (v : Stable s) (j : credit n h≤q) :
    Quiet x n k := by
  intro t r l w
  have stable := prepend [b] v
  by_cases o : t+12≤12*h
  · exact early a d stable o r
  have size : extent b-2+2=extent b := by cases b <;> rfl
  have window {y : Tape} (e : drop y n=prefixTape [b] s) :
      Window y n (extent b-2+2) (raw b).testBit := by
    rw [size]
    rw [prefixTape,prefixTape] at e
    exact (Stage.unpack e).1
  let m := t+12-12*h
  have e : r<extent b-2+2 := by omega
  have g := pass (r:=r) (t:=m) p l full (by unfold credit at j;unfold m;omega)
  have win := window (a.stock d stable)
  rw [Echo,show t+12=12*h+m by unfold m;omega,steps_add,read f.future win e g.1,g.2,previous]
  split
  · have z : h-1<h := by unfold m at *;omega
    obtain ⟨q,u⟩ := cycle a d stable z
    rw [show t=12*(h-1)+m by unfold m at *;omega,steps_add]
    exact (read q (window u) e (by change 2*m≤2*12+r;omega)).symm
  rw [show t=12*h+(m-12) by unfold m at *;omega,steps_add]
  exact (read f.future win e (by omega)).symm

theorem single {q : Int} (p : good u b q=true)
    (a : Distance x n h) (f : Mark (steps x (12*h)) n u)
    (d : drop x n=prefixTape [b] s) (v : Stable s) (j : credit n h≤q) :
    Quiet x n (extent b) := partialTile p (Nat.le_refl _) a f d v j

end Field.Fence

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
