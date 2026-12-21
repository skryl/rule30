import Rule30.BobbinLogicTailPrimePilot

/-! Two stable markers with the same speed on a 48-ray body.
The outgoing adapters restore either orientation of the standard register.
The arbitrary-length reverse boundary is checked separately by Python. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan

namespace Field.Pair.Prime
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 2048


namespace Wave

def initial := digits "2002020122212122"

def body : List Tile := [0,1,0]
def exit (invert : Bool) : List Tile :=
  if invert then [0,2,1,0,0,0,0] else [1,0,2,0,0,0,0]

def tag (b : Bool) :=
  if b then digits "20020200212212" else digits "2002020202122"

private def pathStart : List Hop := [
    ⟨0,[],digits "20021220002020"⟩,
    ⟨1,[],digits "200212200020201222"⟩,
    ⟨1,[],digits "2002020122212122"⟩]

private theorem routeStart : Trio.Panel Pilot.w0 (initial) (tape body) 48 2 := by
  have e : valid (initial) Pilot.w0 body pathStart=true := by decide +kernel
  exact verify e

private def pathEnter : List Hop := [
    ⟨1,[],digits "202121212201"⟩,
    ⟨1,[],digits "20021222120122"⟩,
    ⟨1,[],digits "2002020202122"⟩]

private theorem routeEnter : Trio.Panel (initial) (tag false) (tape body) 48 3 := by
  have e : valid (tag false) (initial) body pathEnter=true := by decide +kernel
  exact verify e

private def pathStay0 : List Hop := [
    ⟨1,[],digits "2021220121"⟩,
    ⟨1,[],digits "200212121212121"⟩,
    ⟨1,[],digits "2002020202122"⟩]

private theorem routeStay0 : Trio.Panel (tag false) (tag false) (tape body) 48 3 := by
  have e : valid (tag false) (tag false) body pathStay0=true := by decide +kernel
  exact verify e

private def pathExit00 : List Hop := [
    ⟨1,[],digits "2002020002"⟩,
    ⟨1,[],digits "202121220"⟩,
    ⟨2,[(14,digits "22120121220122221200")],digits "20020200"⟩,
    ⟨1,[],digits "202121"⟩,
    ⟨1,[],digits "1220"⟩,
    ⟨0,[],digits "200212200020"⟩,
    ⟨1,[],digits "20020201222"⟩]

private theorem routeExit00 : Trio.Panel (tag false) (register false) (tape (exit false)) 124 7 := by
  have e : valid (register false) (tag false) (exit false) pathExit00=true := by decide +kernel
  exact verify e

private def pathExit01 : List Hop := [
    ⟨1,[],digits "20212201"⟩,
    ⟨2,[(14,digits "221201212201222120021")],digits "20012120"⟩,
    ⟨1,[],digits "20021221200"⟩,
    ⟨1,[],digits "20020200"⟩,
    ⟨1,[],digits "202121"⟩,
    ⟨1,[],digits "1220"⟩,
    ⟨0,[],digits "200212200020"⟩]

private theorem routeExit01 : Trio.Panel (tag false) (register true) (tape (exit true)) 124 7 := by
  have e : valid (register true) (tag false) (exit true) pathExit01=true := by decide +kernel
  exact verify e

private def pathStay1 : List Hop := [
    ⟨1,[],digits "2021212220"⟩,
    ⟨1,[],digits "20021221212121"⟩,
    ⟨1,[],digits "20020200212212"⟩]

private theorem routeStay1 : Trio.Panel (tag true) (tag true) (tape body) 48 3 := by
  have e : valid (tag true) (tag true) body pathStay1=true := by decide +kernel
  exact verify e

private def pathExit10 : List Hop := [
    ⟨1,[],digits "200202001"⟩,
    ⟨1,[],digits "20212121"⟩,
    ⟨2,[(14,digits "22120121220122222021")],digits "200212121"⟩,
    ⟨1,[],digits "20020202"⟩,
    ⟨1,[],digits "202122"⟩,
    ⟨1,[],digits "1222"⟩,
    ⟨0,[],digits "200212200020"⟩]

private theorem routeExit10 : Trio.Panel (tag true) (register true) (tape (exit false)) 124 7 := by
  have e : valid (register true) (tag true) (exit false) pathExit10=true := by decide +kernel
  exact verify e

private def pathExit11 : List Hop := [
    ⟨1,[],digits "20212122"⟩,
    ⟨2,[(14,digits "22120121220122221")],digits "20020"⟩,
    ⟨1,[],digits "20020200"⟩,
    ⟨1,[],digits "202121"⟩,
    ⟨1,[],digits "1220"⟩,
    ⟨0,[],digits "200212200020"⟩,
    ⟨1,[],digits "20020201222"⟩]

private theorem routeExit11 : Trio.Panel (tag true) (register false) (tape (exit true)) 124 7 := by
  have e : valid (register false) (tag true) (exit true) pathExit11=true := by decide +kernel
  exact verify e


def stock : Nat → Tape → Tape
  | 0, s => s
  | k+1, s => tape body (stock k s)

theorem pump (k : Nat) (b : Bool) :
    Trio.Panel (tag b) (tag b) (stock k) (48*k) (3*k) := by
  induction k with
  | zero => exact Trio.Logic.idle _
  | succ k ih =>
    rw [Nat.mul_succ,Nat.mul_succ,Nat.add_comm _ 48,Nat.add_comm _ 3]
    have q : Trio.Panel (tag b) (tag b) (tape body) 48 3 := by
      cases b
      · exact routeStay0
      · exact routeStay1
    exact q.follow ih

theorem capture (k : Nat) :
    Trio.Panel Pilot.w0 (tag false) (stock (k+2)) (48*(k+2)) (5+3*k) := by
  rw [show 48*(k+2)=48+(48+48*k) by omega,show 5+3*k=2+(3+3*k) by omega]
  exact routeStart.follow (routeEnter.follow (pump k false))

theorem leave (b inv : Bool) :
    Trio.Panel (tag b) (register (b ^^ inv)) (tape (exit inv)) 124 7 := by
  cases b <;> cases inv
  · exact routeExit00
  · exact routeExit01
  · exact routeExit10
  · exact routeExit11

def pack (k : Nat) (inv : Bool) (s : Tape) :=
  stock k (tape (exit inv) (reserve (3*k+7) s))

/-- Both tags have a common latency and a common physical continuation.
The incoming pulse count can be arbitrary. -/
theorem output {x s : Tape} {n i : Nat} {b : Bool}
    (k : Nat) (inv : Bool) (hn : 2≤n) (h : Distance x n i)
    (a : Mark (steps x (12*i)) n (tag b)) (d : drop x n=pack k inv s) :
    Running (steps x (36*k+84)) (n+(48*k+124)) i (b ^^ inv) ∧
    drop (steps x (36*k+84)) (n+(48*k+124))=s := by
  rw [show 36*k+84=12*(3*k+7) by omega]
  obtain ⟨r,z,t⟩ := Weight.Six.carry ((pump k b).follow (leave b inv)) hn h a d
  exact ⟨⟨r,z⟩,t⟩

end Wave
end Field.Pair.Prime
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
