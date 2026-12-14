import Rule30.CompassBeamTrial

/-!
Each competitor is just a pair of adjacent cells moving one site
left per tick. The first departure from 01 gives both the time
and the last bit of the traveled distance.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Race
open Queue (Panel)
open Ruler (frame)

def pair (x : Row) (s : Int) (t : Nat) : Option Nat :=
  if run x t (s-t) then
    if run x t (s-t-1) then some (2*t+1) else none
  else some (2*t)

def Hit (x : Row) (s : Int) (d : Nat) : Prop :=
  pair x s (d/2)=some d ∧ ∀ t<d/2, pair x s t=none

theorem unique {x : Row} {s : Int} {a b : Nat} (p : Hit x s a) (q : Hit x s b) :
    a=b := by
  by_cases u : a/2<b/2
  · have := q.2 _ u;rw [p.1] at this;contradiction
  by_cases v : b/2<a/2
  · have := p.2 _ v;rw [q.1] at this;contradiction
  have h := p.1
  rw [show a/2=b/2 by omega,q.1] at h
  exact (Option.some.inj h).symm

theorem contact {q : Panel} {x : Row} {j : Nat} (h : q.touch x j) :
    Hit x q.source (q.distance j) := by
  obtain ⟨a,b⟩ := (q.blank _ _).mp h.1
  obtain ⟨p,r,_⟩ := q.geometry j
  have k : HeadContact.Stops x q.source (q.distance j) := by
    rw [HeadContact.stops_iff a p,r]
    exact ⟨fun i lo hi => b _ (by omega) hi,h.2⟩
  obtain ⟨f,u⟩ := k.contact a
  constructor
  · unfold pair
    split at u
    · rw [u,if_neg (by decide),show 2*(q.distance j/2)=q.distance j by omega]
    rw [u.2,u.1,show 2*(q.distance j/2)+1=q.distance j by omega]
    rfl
  intro t g
  rw [pair,(f _ g).2,(f _ g).1]
  rfl

def unit (q : Panel) (k : Nat) := q.P*2^k

theorem positive (q : Panel) (k : Nat) : 0<unit q k :=
  Nat.mul_pos (q.e.positive _) (Nat.two_pow_pos _)

theorem short (q : Panel) (k : Nat) : q.distance k/2<unit q k := by
  have a := (q.e.bounds (q.i+k)).2
  rw [HeadContact.Train.spacing,Nat.pow_add,←Nat.mul_assoc q.e.period] at a
  unfold unit Tally.Board.P Tally.Board.distance HeadContact.Train.spacing
  omega

theorem farther (q : Panel) {i j : Nat} (h : i<j) : q.distance i<q.distance j := by
  have a := q.decreasing h
  have b := q.geometry i
  have c := q.geometry j
  omega

def Leg (x : Row) (s : Int) (u n d : Nat) := Hit (frame x (u*n)) s d

theorem ground (x : Row) (s : Int) (u n t : Nat) :
    pair (frame x (u*n)) s t=
      if run x (u*n+t) (↑(u*n:Nat)+s-t) then
        if run x (u*n+t) (↑(u*n:Nat)+s-t-1) then some (2*t+1) else none
      else some (2*t) := by
  have e (i : Int) :
      run (frame x (u*n)) t i=run x (u*n+t) (↑(u*n:Nat)+i) := by
    have h := congrFun (Ruler.add x (u*n) t) (i-↑t)
    unfold frame at *
    rw [show i-↑t+↑(u*n+t:Nat)=↑(u*n:Nat)+i by omega,Int.sub_add_cancel] at h
    exact h.symm
  rw [pair,e,e,show ↑(u*n:Nat)+(s-↑t)=↑(u*n:Nat)+s-t by omega,
    show ↑(u*n:Nat)+(s-↑t-1)=↑(u*n:Nat)+s-t-1 by omega]

end Rule30.Rotor.Front.Pair.Compass.Race
