import Rule30.LampStopOctaveWatchPending

/-!
Factor the monitor just after a command has produced its new raw bit.
Even the 91-cycle speed measurement for this command is still ahead.
Each literal replacement has the same duration as the original command.
-/
namespace Rule30.LampStop.Octave.Watch
open HiddenFollow.Phase
open Grid.Revisit.PhaseCounter.Delay
open Wander (Cmd space time value)
open Lookup (weight Flight)

def beginAt (P : Nat) (u : List Unary.Op) (a : Unary.Op) :=
  (Shield.guard (P+1)++tasks u)++[Cmd.op a]
def future (n : Nat) (v : List Unary.Op) :=
  (weight 1 true++tasks v)++(entry (sign n)++Lookup.gate false)
def ahead (n : Nat) (v : List Unary.Op) (k : Nat) :=
  (weight 1 true++tasks v)++entry (2*(n-k)+1)
def lit (b : Bool) : Unary.Op := if b then .one else .zero
def revised (d : Bool) (u : List Unary.Op) (b : Bool) (v : List Unary.Op) :=
  tally d u+b.toNat+tally b v

variable {x : Row} {d b c : Bool} {i j : Int} {P n T k : Nat}
variable {w z : List Cmd} {u v : List Unary.Op}

theorem tasks_add (u v : List Unary.Op) : tasks (u++v)=tasks u++tasks v := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [List.cons_append,tasks,tasks,ih,List.append_assoc]

theorem tally_add (d : Bool) (u v : List Unary.Op) :
    tally d (u++v)=tally d u+tally (state d u) v := by
  induction u generalizing d with
  | nil => simp [tally,state]
  | cons a u ih => rw [List.cons_append,tally,tally,state,ih,Nat.add_assoc]

theorem updated (d : Bool) (u : List Unary.Op) (b : Bool) (v : List Unary.Op) :
    tally d (u++lit b::v)=revised d u b v := by
  rw [tally_add,tally,show (lit b).apply (state d u)=b by cases b <;> rfl,revised,Nat.add_assoc]

theorem split_layout (P : Nat) (u : List Unary.Op) (a : Unary.Op) (v : List Unary.Op) :
    layout P (u++a::v)=beginAt P u a++future (u.length+(v.length+1)) v := by
  simp only [layout,commands,beginAt,future,List.length_append,List.length_cons,tasks_add,
    tasks,task,List.append_assoc,List.cons_append,List.nil_append]

theorem split_route (P : Nat) (u : List Unary.Op) (a : Unary.Op) (v : List Unary.Op) (k : Nat) :
    route P (u++a::v) k=beginAt P u a++ahead (u.length+(v.length+1)) v k := by
  simp only [route,beginAt,ahead,List.length_append,List.length_cons,tasks_add,tasks,task,
    List.append_assoc,List.cons_append,List.nil_append]

theorem current (P : Nat) (d : Bool) (u : List Unary.Op) (a : Unary.Op) :
    space (beginAt P u a)=2388*(P+1)+1129197*u.length+4983 ∧
    time d (beginAt P u a)+6188*tally d u=1776*(P+1)+849496*u.length+3742 ∧
    value d (beginAt P u a)=a.apply (state d u) := by
  obtain ⟨s,_,g,t,_⟩ := Wander.algebra d (Shield.guard (P+1)++tasks u) [.op a]
  obtain ⟨c,k,b⟩ := account d P u
  rw [beginAt,s,t,g,c,b,show time (state d u) [.op a]=3742 by rfl]
  exact ⟨rfl,by omega,rfl⟩

theorem unchanged (P : Nat) (d : Bool) (u : List Unary.Op) (a b : Unary.Op) (j : Int) :
    instant d (beginAt P u b)=instant d (beginAt P u a) ∧
    contact j d (beginAt P u b)=contact j d (beginAt P u a) := by
  obtain ⟨r,t,_⟩ := current P d u a
  obtain ⟨s,k,_⟩ := current P d u b
  unfold instant contact
  omega

theorem enough (P n : Nat) (d : Bool) (u : List Unary.Op) (a : Unary.Op) (l : u.length<n) :
    535<contact (origin P n) d (beginAt P u a) ∧ instant d (beginAt P u a)≤last P n := by
  obtain ⟨s,t,_⟩ := current P d u a
  have f := limit d u
  unfold instant contact origin last
  omega

theorem remaining (f : Flight d (w++z) (j-161) b)
    (l : 514+time d (w++z)=T) (c0 : value d w=c) :
    Flight c z (contact j d w) b ∧ instant d w+time c z=T := by
  obtain ⟨a,_,g,k,_⟩ := Wander.algebra d w z
  obtain ⟨q,r⟩ := f
  rw [a,k,c0] at q
  rw [g,c0] at r
  rw [k,c0] at l
  exact ⟨⟨by unfold contact;omega,r⟩,by unfold instant;omega⟩

theorem pending (a : Unary.Op)
    (h : Ready x (origin P n) T (layout P (u++a::v)) d)
    (e : n=u.length+(v.length+1)) (f : T=last P n) :
    Pending (run x (instant d (beginAt P u a))) (contact (origin P n) d (beginAt P u a))
      (T-instant d (beginAt P u a)) (future n v) (a.apply (state d u)) := by
  have g := enough P n d u a (by omega)
  rw [split_layout,←e] at h
  rw [←(current P d u a).2.2]
  exact h.waiting g.1 (by omega)

theorem ahead_split (v : List Unary.Op) (l : 0<k) (q : k≤n) :
    ∃w, future n v=ahead n v k++w := by
  refine ⟨entry (2*k-1)++Lookup.gate false,?_⟩
  rw [future,ahead,show sign n=2*(n-k)+1+(2*k-1) by unfold sign;omega,entry_more]
  simp only [List.append_assoc]

theorem weight_start : ∃q, weight 1 true=.bare::q := by
  unfold weight Lookup.cycle
  rw [show 1*91=90+1 by decide,Lookup.repeatBlock]
  exact ⟨_,rfl⟩

end Rule30.LampStop.Octave.Watch
