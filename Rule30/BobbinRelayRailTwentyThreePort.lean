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

/-! Two consecutive samples form a clocked parity port. Every earlier
pair is 00. At the end of the count it is 01 or 10. -/
namespace Port

def trigger := digits "21212122220212122001220122212122001220"
def stop (b : Bool) : Trace := if b then [hot,cold] else [warm,hot]
def slot (b : Bool) := v.reverse.take 11 ++ stop b
def packet (b : Bool) := front v 8 ++ slot b

theorem checked (b : Bool) : examine 240 (word b) [] trigger (packet b)=true := by
  cases b <;> decide +kernel

theorem add (a : Trace) (k j : Nat) : front a (k+j)=front a k ++ front a j := by
  rw [front,train,Nat.add_comm,append_train,List.reverse_append];rfl

variable {x : Tape} {n k j m : Nat} {b : Bool}

theorem release (hn : 2≤n) (h : Future x n trigger) (w : Window x n width (plate b)) :
    Future x (n+width) (packet b) := by
  have e (a : Trace) : examine 240 (word b) a trigger (packet b)=
      examine 240 (word b) [] trigger (packet b) := by rfl
  exact examine_ok hn (l:=240) (w:=word b) w rfl h ((e _).trans (checked b))

theorem emit (hn : 2≤n) (h : Future x n (front u k ++ trigger))
    (w : Window x n width (plate b)) :
    Future x (n+width) (front v (k+8) ++ slot (phase b k)) := by
  obtain ⟨f,g,r⟩ := forward h w
  rw [add,List.append_assoc]
  apply Future.join f
  rw [front_len (t:=v) rfl]
  exact release hn g r

def time (j : Nat) := 23*j+195
def bits (x : Tape) (m j : Nat) :=
  (steps x (time j) m,steps x (time j+1) m)

private theorem pair {s t : Trace} {q r : Carry}
    (h : Future x (m+1) (s ++ q :: r :: t)) :
    (steps x s.length m,steps x (s.length+1) m)=(q.bit,r.bit) := by
  have f := Live.split (u:=s.reverse) (a:=q :: r :: t)
    (by rw [List.reverse_reverse];exact h : Future x (m+1) (s.reverse.reverse ++ q :: r :: t))
  rw [List.length_reverse] at f
  rw [←forward_tick,(future_cons.mp f.2).1,←forward_tick,steps,(future_cons.mp (future_cons.mp f.2).2).1]

private theorem point {t : Trace} {q r : Carry}
    (h : Future x (m+1) (front v (j+8) ++ (v.reverse.take 11 ++ q :: r :: t))) :
    bits x m j=(q.bit,r.bit) := by
  rw [←List.append_assoc] at h
  have p := pair h
  rw [List.length_append,front_len (t:=v) rfl,show (v.reverse.take 11).length=11 by rfl,
    show 23*(j+8)+11=time j by unfold time;omega] at p
  exact p

theorem ready (hn : 2≤n) (h : Future x n (front u k ++ trigger))
    (w : Window x n width (plate b)) :
    bits x (n+241) k=(phase b k,!phase b k) := by
  have z := emit hn h w
  rw [slot,stop] at z
  cases p : phase b k <;> rw [p] at z
  · exact point (q:=warm) (r:=hot) (t:=[]) z
  · exact point (q:=hot) (r:=cold) (t:=[]) z

theorem earlier (hn : 2≤n) (h : Future x n (front u k ++ trigger))
    (w : Window x n width (plate b)) (l : j<k) :
    bits x (n+241) j=(false,false) := by
  have z := emit hn h w
  have q (s : Trace) : front v 1 ++ s =
      v.reverse.take 11 ++ cold :: cold :: (v.reverse.drop 13 ++ s) := by rfl
  rw [show k+8=j+8+(1+(k-j-1)) by omega,add,add v 1,
      List.append_assoc,List.append_assoc,q] at z
  exact point z

end Port

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree
