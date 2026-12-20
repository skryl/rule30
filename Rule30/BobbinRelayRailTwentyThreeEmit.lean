import Rule30.BobbinRelayRailTwentyThree
import Rule30.BobbinRelayRailTwinLiveBoot
import Rule30.BobbinRelayRailTwentyThreeFront
import Rule30.BobbinRelayRailTwinSample

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree
open RingScan Carry Shadow.Control Counter Fifteen Fifteen.Branch.Pick
open Fifteen.Branch.Pick.Short.Growth Fifteen.Branch.Pick.Short.Twin
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 24000000

/-! At the marker the hidden parity bit reaches the far edge. The first
180 outgoing trits after the original count match in both cases. -/

def trigger := digits "222021202021222221212200"
def wait := front v 7 ++ v.reverse.take 19
def signal (b : Bool) := if b then cold else hot
def output (b : Bool) := wait ++ [signal b]

theorem wait_len : wait.length=180 := rfl

theorem tested (b : Bool) : examine 240 (word b) [] trigger (output b)=true := by
  cases b <;> decide +kernel

variable {x : Tape} {n k : Nat} {b : Bool}

theorem release (hn : 2≤n) (h : Future x n trigger) (w : Window x n width (plate b)) :
    Future x (n+width) (output b) := by
  have e (a : Trace) : examine 240 (word b) a trigger (output b)=
      examine 240 (word b) [] trigger (output b) := by rfl
  exact examine_ok hn (l:=240) (w:=word b) w rfl h ((e _).trans (tested b))

theorem emit (hn : 2≤n) (h : Future x n (front u k ++ trigger))
    (w : Window x n width (plate b)) :
    Future x (n+width) (front v k ++ output (phase b k)) := by
  obtain ⟨f,g,r⟩ := forward h w
  apply Future.join f
  rw [front_len (t:=v) rfl]
  exact release hn g r

theorem read {m : Nat} {s : Trace} (p : Future x (m+1) (s ++ [signal b])) :
    steps x s.length m=(!b) := by
  have f := Live.split (u:=s.reverse) (a:=[signal b])
    (by rw [List.reverse_reverse];exact p : Future x (m+1) (s.reverse.reverse ++ [signal b]))
  rw [List.length_reverse] at f
  rw [←forward_tick,(future_cons.mp f.2).1]
  cases b <;> rfl

theorem sample (hn : 2≤n) (h : Future x n (front u k ++ trigger))
    (w : Window x n width (plate b)) :
    steps x (23*k+180) (n+241)=(!phase b k) := by
  have q := emit hn h w
  rw [output,←List.append_assoc] at q
  have z := read (m:=n+241) q
  rw [List.length_append,front_len (t:=v) rfl,wait_len] at z
  exact z

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree
