import Rule30.LampStopOctaveWatchCount

/-!
Travel across the common guard and counted commands. An earlier hit
lands at a high literal. Zero high commands give the last, low literal.
-/
namespace Rule30.LampStop.Octave.Watch
open HiddenFollow.Phase
open Wander (Cmd space time value)
open Lookup (Flight gate)
open Grid.Revisit.PhaseCounter.Delay

def route (P : Nat) (u : List Unary.Op) (k : Nat) :=
  (Shield.guard (P+1)++tasks u)++entry (2*(u.length-k)+1)

theorem width (P : Nat) (u : List Unary.Op) :
    space (layout P u)=2388*(P+1)+1153905*u.length+12354 := by
  rw [layout,commands,←List.append_assoc,(Wander.algebra true _ _).1,
    (account true P u).1,(Wander.algebra true _ _).1,(entries true _).1,
    show space (gate false)=12354 by rfl]
  unfold sign
  omega

theorem fits (P : Nat) (u : List Unary.Op) :
    Fits (origin P u.length) (last P u.length) (layout P u) := by
  rw [Fits,width]
  unfold origin last
  omega

theorem entry_more (a b : Nat) : entry (a+b)=entry a++entry b := by
  induction a with
  | zero => rw [Nat.zero_add];rfl
  | succ a ih =>
    rw [Nat.succ_add,show entry (a+b+1)=gate true++entry (a+b) by rfl,
      show entry (a+1)=gate true++entry a by rfl,ih,List.append_assoc]

theorem shorter (P : Nat) (u : List Unary.Op) (k : Nat) (l : 0<k) (q : k≤u.length) :
    ∃w, layout P u=route P u k++w := by
  refine ⟨entry (2*k-1)++gate false,?_⟩
  rw [layout,commands,route,show sign u.length=2*(u.length-k)+1+(2*k-1) by unfold sign;omega,
    entry_more]
  simp only [List.append_assoc]

theorem high (P : Nat) (d : Bool) (u : List Unary.Op) :
    let k := tally d u
    Flight d (route P u k) (origin P u.length-161) true ∧
    514+time d (route P u k)=stamp P u.length k := by
  let k := tally d u
  have m : k≤u.length := limit _ _
  obtain ⟨a,_,g,z,_⟩ := Wander.algebra d (Shield.guard (P+1)++tasks u) (entry (2*(u.length-k)+1))
  obtain ⟨b,t,r⟩ := account d P u
  obtain ⟨c,e,f⟩ := entries (state d u) (2*(u.length-k)+1)
  change time d _ +6188*k=_ at t
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [route,a,z,r,b,c,e];unfold origin;omega
  · rw [route,g,r,f,if_neg (by omega)]
  rw [route,z,r,e];unfold stamp last;omega

theorem low (P : Nat) (d : Bool) (u : List Unary.Op) (l : tally d u=0) :
    Flight d (layout P u) (origin P u.length-161) false ∧
    514+time d (layout P u)=last P u.length := by
  let r := (Shield.guard (P+1)++tasks u)
  let s := entry (sign u.length)
  obtain ⟨b,t,h⟩ := account d P u
  obtain ⟨_,_,g,z,_⟩ := Wander.algebra d r (s++gate false)
  obtain ⟨_,_,f,y,_⟩ := Wander.algebra (state d u) s (gate false)
  have q := (entries (state d u) (sign u.length)).2.1
  have a : 514+time d (layout P u)=last P u.length := by
    rw [layout,commands,←List.append_assoc,z,h,y,q,
      show time (value (state d u) s) (gate false)=9260 by cases value (state d u) s <;> rfl]
    dsimp only [r]
    unfold sign last
    omega
  refine ⟨⟨?_,?_⟩,a⟩
  · have w := fits P u
    unfold Fits at w
    omega
  rw [layout,commands,←List.append_assoc,g,h,f,(Lookup.gate_flight _ false).result]

end Rule30.LampStop.Octave.Watch
