import Rule30.BobbinRelayRailTwentyThree
import Rule30.BobbinRelayRailTwinLiveBoot
import Rule30.BobbinRelayRailTwentyThreePort

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree
open RingScan Carry Shadow.Control Counter Fifteen Fifteen.Branch.Pick
open Fifteen.Branch.Pick.Short.Growth Fifteen.Branch.Pick.Short.Twin
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 24000000

/-! The next ray turns the pair into a strobe followed by the parity
itself. It starts high. The rest of the continuation is arbitrary. -/
namespace Port

def output (x : Tape) (n j : Nat) :=
  (steps x (time j+1) n,steps x (time j+2) n)

private theorem repeated (x : Tape) (k : Nat) :
    fillTrace (train v [] k) x 0=x 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change fillTrace (v ++ train v [] k) x 0=_
    rw [fill_append,←ih]
    generalize fillTrace (train v [] k) x=y
    have g (x : Tape) : fillTrace v x 0=x 0 := by
      have p : ∀ i<1,x i=(fun _ => x 0) i := by intro i hi;rw [show i=0 by omega]
      rw [fillLocalMany p _ 0 (by decide)]
      cases x 0 <;> decide +kernel
    exact g _

variable {x : Tape} {n k j m : Nat} {b : Bool}

private theorem observe {t : Trace} {q r : Carry} (l : x m=true)
    (h : Future x m (front v (j+8) ++ (v.reverse.take 11 ++ q :: r :: t))) :
    output x m j=(q.opened,q.opened ^^ r.opened) := by
  rw [←List.append_assoc] at h
  have f := Live.split (u:=(front v (j+8) ++ v.reverse.take 11).reverse) (a:=q :: r :: t)
    (by rw [List.reverse_reverse];exact h : Future x m
      ((front v (j+8) ++ v.reverse.take 11).reverse.reverse ++ q :: r :: t))
  rw [List.length_reverse,List.length_append,front_len (t:=v) rfl,
    show (v.reverse.take 11).length=11 by rfl,show 23*(j+8)+11=time j by unfold time;omega] at f
  have h₀ : steps x (time j) m=false := by
    have e := f.1
    rw [At,List.length_reverse,List.length_append,front_len (t:=v) rfl,
      show (v.reverse.take 11).length=11 by rfl,show 23*(j+8)+11=time j by unfold time;omega] at e
    change drop (steps x (time j)) m 0=_
    rw [Repeat.before,e,List.reverse_append,front,List.reverse_reverse,fill_append]
    have g (y : Tape) : fillTrace (v.reverse.take 11).reverse y 0=(!y 0) := by
      have p : ∀ i<1,y i=(fun _ => y 0) i := by intro i hi;rw [show i=0 by omega]
      rw [fillLocalMany p _ 0 (by decide)]
      cases y 0 <;> decide +kernel
    rw [g,repeated]
    exact congrArg Bool.not l
  have advance {y : Tape} {z : Carry} {ts : Trace} (p : Future y m (z :: ts)) :
      push y m=(y m ^^ z.opened) := by
    have a := congrFun (Repeat.before y m 1) 0
    change push y m=(y m ^^ (state (push y) m).opened) at a
    rw [(future_cons.mp p).1] at a
    exact a
  rw [output,show time j+2=time j+1+1 by omega,steps,steps,steps,advance (future_cons.mp f.2).2,
    advance f.2,h₀,Bool.false_xor]

theorem pulse (hn : 2≤n) (h : Future x n (front u k ++ trigger))
    (w : Window x n width (plate b)) (l : x (n+width)=true) :
    output x (n+width) k=(true,phase b k) := by
  have z := emit hn h w
  rw [slot,stop] at z
  cases p : phase b k <;> rw [p] at z
  · exact observe (q:=warm) (r:=hot) (t:=[]) l z
  · exact observe (q:=hot) (r:=cold) (t:=[]) l z

theorem quiet (hn : 2≤n) (h : Future x n (front u k ++ trigger))
    (w : Window x n width (plate b)) (l : x (n+width)=true) (p : j<k) :
    output x (n+width) j=(false,false) := by
  have z := emit hn h w
  have q (s : Trace) : front v 1 ++ s =
      v.reverse.take 11 ++ cold :: cold :: (v.reverse.drop 13 ++ s) := by rfl
  rw [show k+8=j+8+(1+(k-j-1)) by omega,add,add v 1,
      List.append_assoc,List.append_assoc,q] at z
  exact observe l z

end Port

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree
