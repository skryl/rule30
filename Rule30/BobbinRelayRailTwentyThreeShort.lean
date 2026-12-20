import Rule30.BobbinRelayRailTwentyThree
import Rule30.BobbinRelayRailTwinLiveBoot
import Rule30.BobbinRelayRailTwentyThreeFront
import Rule30.BobbinRelayRailTwinSample
import Rule30.BobbinRelayRailTwentyThreePort

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree
open RingScan Carry Shadow.Control Counter Fifteen Fifteen.Branch.Pick
open Fifteen.Branch.Pick.Short.Growth Fifteen.Branch.Pick.Short.Twin
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 24000000

/-! The first sixteen rays support a parity test with a two-trit
release marker. Both possible second trits produce the same output.
All later incoming trits may be arbitrary. -/
namespace Tap

def bits (b : Bool) := (word b) % 2^16
def marker (a : Bool) : Trace := [hot,if a then warm else cold]
def tail (b : Bool) := if b then digits "0012201220200" else digits "0212201212220"

variable {x : Tape} {n k j : Nat} {a b : Bool} {t : Trace}

theorem arrival (h : Future x n (front u k ++ t))
    (w : Window x n 16 (bits b).testBit) :
    Future (steps x (23*k)) n t ∧
    Window (steps x (23*k)) n 16 (bits (phase b k)).testBit := by
  obtain ⟨g,f⟩ := Live.split h
  rw [At,len (t:=u) rfl] at g
  rw [len (t:=u) rfl] at f
  have base (c : Bool) (i : Nat) (l : i<16) : (bits c).testBit i=plate c i := by
    simp only [bits,plate,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and]
  have source : ∀ i<16,drop x n i=plate b i := fun i l => (w i l).trans (base b i l)
  refine ⟨f,?_⟩
  intro i l
  change drop (steps x (23*k)) n i=_
  rw [Repeat.before,g,fillLocalMany source _ i l,base _ _ l]
  exact fill_power _ _ _ (by unfold width;omega)

private theorem checked (b a : Bool) (z : Trace) :
    examine 14 (bits b) z (marker a) (tail b)=true := by
  cases b <;> cases a <;> rfl

theorem release (hn : 2≤n) (h : Future x n (marker a)) (w : Window x n 16 (bits b).testBit) :
    Future x (n+16) (tail b) :=
  examine_ok hn w rfl h (checked b a _)


def ongoing (b : Bool) := if b then digits "0012201220202" else digits "0212201212212"

theorem active (hn : 2≤n) (h : Future x n u.reverse) (w : Window x n 16 (bits b).testBit) :
    Future x (n+16) (ongoing b) := by
  have e (b : Bool) : examine 14 (bits b) [] u.reverse (ongoing b)=true := by
    cases b <;> decide +kernel
  have z (r : Trace) :
      examine 14 (bits b) r u.reverse (ongoing b)=examine 14 (bits b) [] u.reverse (ongoing b) := by
    cases b <;> rfl
  exact examine_ok hn w rfl h ((z _).trans (e b))

def pair (x : Tape) (n j : Nat) :=
  (steps x (23*j+11) (n+15),steps x (23*j+12) (n+15))

private theorem last {q r : Carry} {s : Trace} (l : s.length=11)
    (h : Future x (n+16) (s ++ [q,r])) :
    (steps x 11 (n+15),steps x 12 (n+15))=(q.bit,r.bit) := by
  have f := Live.split (u:=s.reverse) (a:=[q,r])
    (by rw [List.reverse_reverse];exact h : Future x (n+16) (s.reverse.reverse ++ [q,r]))
  rw [List.length_reverse,l] at f
  rw [←forward_tick,(future_cons.mp f.2).1,←forward_tick,steps,(future_cons.mp (future_cons.mp f.2).2).1]

private theorem value (h : Future x (n+16) (tail b)) :
    (steps x 11 (n+15),steps x 12 (n+15))=(!b,false) := by
  cases b
  · exact last (s:=(tail false).take 11) (q:=hot) (r:=cold) rfl h
  exact last (s:=(tail true).take 11) (q:=cold) (r:=cold) rfl h

private theorem working (h : Future x (n+16) (ongoing b)) :
    (steps x 11 (n+15),steps x 12 (n+15))=(false,true) := by
  cases b
  · exact last (s:=(ongoing false).take 11) (q:=warm) (r:=hot) rfl h
  exact last (s:=(ongoing true).take 11) (q:=cold) (r:=hot) rfl h

theorem ready (hn : 2≤n) (h : Future x n (front u k ++ marker a))
    (w : Window x n 16 (bits b).testBit) :
    pair x n k=(!phase b k,false) := by
  obtain ⟨f,p⟩ := arrival h w
  rw [pair,steps_add,steps_add]
  exact value (release hn f p)

theorem earlier (hn : 2≤n) (h : Future x n (front u k ++ marker a))
    (w : Window x n 16 (bits b).testBit) (l : j<k) :
    pair x n j=(false,true) := by
  rw [show k=j+(1+(k-j-1)) by omega,Port.add,Port.add u 1,
      List.append_assoc,List.append_assoc] at h
  obtain ⟨f,p⟩ := arrival h w
  have g := (Live.split (u:=u) f).1
  have z : Future (steps x (23*j)) n u.reverse := by
    rw [Future,List.length_reverse,List.reverse_reverse]
    exact g
  rw [pair,steps_add,steps_add]
  exact working (active hn z p)

end Tap

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree
