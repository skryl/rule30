import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystal

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A path checker for changing carrier phase. Only a short final trace
travels in each certificate entry. Previously completed periods are
handled symbolically so every input count uses the same certificate.
-/

namespace Field.Crystal
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r l m w j : Nat} {u v z a b : Trace}
structure Hop where
  span : Nat
  pulse : Trace
  tail : Trace
  gain : Nat

def Hop.accept (g : Hop) (w : Nat) (a u : Trace) :=
  decide (2≤g.span) && decide (4≤u.length) && decide (a.length=g.pulse.length) &&
  walk a w.testBit g.span == g.pulse &&
  Repeat.manyBits a w % 2^g.span == w % 2^g.span &&
  examine (g.span-2) w [] u (film g.pulse g.gain g.tail)

theorem film_more (a : Trace) (i k : Nat) (u : Trace) :
    film a i (film a k u)=film a (i+k) u := by
  rw [film,film,film,Nat.add_comm i,append_train,List.reverse_append,List.append_assoc]

theorem Hop.law {g : Hop} (a₀ : g.accept w a u=true) (i : Nat) :
    Piece (film a i u) (film g.pulse (i+g.gain) g.tail) g.span w := by
  simp only [accept,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at a₀
  obtain ⟨⟨⟨⟨⟨m,h⟩,d⟩,p⟩,e⟩,r⟩ := a₀
  have v : Piece u (film g.pulse g.gain g.tail) g.span w := by
    have y : Piece u (film g.pulse g.gain g.tail) (g.span-2+2) w := piece h r
    rwa [Nat.sub_add_cancel m] at y
  rw [←film_more]
  intro x n hn h y
  exact v.lift (steady p e) d i hn h y

def reach : List Hop → Nat
  | [] => 0
  | g::gs => g.span+reach gs

def gain : List Hop → Nat
  | [] => 0
  | g::gs => g.gain+gain gs

def accepts (b v : Trace) : List Hop → Nat → Trace → Trace → Bool
  | [],_,a,u => a == b && u == v
  | g::gs,w,a,u => g.accept (w % 2^g.span) a u &&
    accepts b v gs (w >>> g.span) g.pulse g.tail

theorem path {gs : List Hop} (e : accepts b v gs w a u=true) (i : Nat) :
    Piece (film a i u) (film b (i+gain gs) v) (reach gs) w := by
  induction gs generalizing i a u w with
  | nil =>
    simp only [accepts,Bool.and_eq_true,beq_iff_eq] at e
    intro x n _ p _
    rw [reach,gain,Nat.add_zero,Nat.add_zero,←e.1,←e.2]
    exact p
  | cons g gs ih =>
    rw [accepts,Bool.and_eq_true] at e
    rw [reach,gain,←Nat.add_assoc]
    exact Piece.join (g.law e.1 i) (ih e.2 _)

end Field.Crystal

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
