import Rule30.LampStopOctaveMeterPending

/-!
Split after a single sign update. Every such split has a charge rail
still to go, even for an uncharged command. The replacement sign does
not affect the prefix timing or the remaining western commands.
-/
namespace Rule30.LampStop.Octave.Meter
open HiddenFollow.Phase
open Wander (Cmd space time value)
open Watch (Pending)
open Lookup (Flight)

def before (u : List Job) (a : Job) := tasks u++[Cmd.op a.act]
def after (B n : Nat) (c : Bool) (v : List Job) := rail c++rest B n v
def ahead (B n : Nat) (c : Bool) (v : List Job) (z : Int) :=
  rail c++(tasks v++(clear++field (B+n+1-z.toNat)))

def Job.literal (a : Job) (b : Bool) : Job := ⟨if b then .one else .zero,a.count⟩
def revised (X : Nat) (u : List Job) (a : Job) (b : Bool) (v : List Job) :=
  register X u+a.amount b+change b v

theorem updated (X : Nat) (u : List Job) (a : Job) (b : Bool) (v : List Job) :
    register X (u++a.literal b::v)=revised X u a b v := by
  rw [register,(join true u _).2,change,Job.effect,
    show (a.literal b).act.apply (state true u)=b by cases b <;> rfl,
    revised,register,Int.add_assoc,Int.add_assoc]
  rfl

theorem split_layout (B : Nat) (u : List Job) (a : Job) (v : List Job) :
    layout B (u++a::v)=before u a++after B (u.length+(v.length+1)) a.count v := by
  simp only [layout,fixed,after,rest,before,List.length_append,List.length_cons,tasks_add,
    tasks,task,List.append_assoc,List.cons_append,List.nil_append]

theorem split_path (B : Nat) (u : List Job) (a : Job) (v : List Job) (z : Int) :
    path B (u++a::v) z=before u a++ahead B (u.length+(v.length+1)) a.count v z := by
  simp only [path,fixed,ahead,before,List.length_append,List.length_cons,tasks_add,
    tasks,task,List.append_assoc,List.cons_append,List.nil_append]

theorem rail_start (c : Bool) : ∃q,rail c=.bare::q := by
  unfold rail Lookup.cycle
  rw [show 90=89+1 by decide,Lookup.repeatBlock]
  exact ⟨_,rfl⟩

theorem now (j : Int) (A B X : Nat) (u : List Job) (a : Job) :
    track A B X (before u a)=epoch A B X u+3742 ∧
    site j A B X (before u a)=position j A B X u-1241 ∧
    value true (before u a)=a.act.apply (controller u) := by
  obtain ⟨m,_,g,t,_⟩ := Wander.algebra true (tasks u) [.op a.act]
  unfold before epoch position site track
  rw [m,g,t,show space [.op a.act]=4983 by rfl,
    show time (value true (tasks u)) [.op a.act]=3742 by rfl,(cost true u).2.2]
  exact ⟨by omega,by omega,rfl⟩

variable {x : Row} {A B X n : Nat} {u v : List Job} {a : Job}

theorem enough (y : X≤B) (p : u.length<n) :
    535<position (origin A n) A B X u-1241 ∧ epoch A B X u+3742≤last A B n := by
  have h := coordinates (origin A n) (A:=A) u y
  have g := bound true u
  unfold register origin at *
  unfold last date
  omega

theorem pending (h : Ready x A B X (u++a::v)) (e : n=u.length+(v.length+1)) :
    Pending (run x (epoch A B X u+3742)) (position (origin A n) A B X u-1241)
      (last A B n-(epoch A B X u+3742)) (after B n a.count v) (a.act.apply (controller u)) := by
  obtain ⟨t,i,d⟩ := now (origin A n) A B X u a
  have g := enough (A:=A) (u:=u) (n:=n) h.capacity (by omega)
  have r := h.waiting (split_layout B u a v) (by rw [List.length_append,List.length_cons,←e,i];exact g.1)
    (by rw [List.length_append,List.length_cons,←e,t];exact g.2)
  rwa [List.length_append,List.length_cons,←e,t,i,d] at r

theorem residual (B : Nat) (u : List Job) (a : Job) (v : List Job) (z : Int) (h : 0<z) :
    ∃w,after B (u.length+(v.length+1)) a.count v=
      ahead B (u.length+(v.length+1)) a.count v z++w := by
  obtain ⟨w,k⟩ := take B (u++a::v) z h
  rw [split_layout,split_path,List.append_assoc] at k
  exact ⟨w,List.append_cancel_left k⟩

end Rule30.LampStop.Octave.Meter
