import Rule30.LampStopOctaveMeterSplit

/-!
A single-site intervention on a generated sign controls the current
charge and the entire subsequent evolution of this register. No part
of the cap is reinstalled. The new result can cross zero either way.
-/
namespace Rule30.LampStop.Octave.Meter
open HiddenFollow.Phase
open HiddenFollow.Pair (Bits)
open HiddenTile.Relay (put)
open Grid.Revisit.PhaseCounter.Delay.Latch (First)
open Wander (Cmd space time value)
open Watch (Pending)
open Lookup (Flight)

variable {x : Row} {A B X n t : Nat} {u v : List Job} {a : Job}
variable {p r : List Cmd} {j : Int} {b : Bool} {N k : Nat} {q : Bits}

def Trial (x : Row) (A B n t : Nat) (z : Int) :=
  (detector.eventually x ↔ 0<z) ∧ (0<z → first x (stamp A B n z-t))

theorem rest_first (h : arrival A B X+500+time true (p++r)=t)
    (s : j-↑(space (p++r))-675+↑t=0) (v1 : value true (p++r)=false) :
    Flight (value true p) r (site j A B X p) false ∧
    track A B X p+time (value true p) r=t := by
  obtain ⟨m,_,g,y,_⟩ := Wander.algebra true p r
  rw [y] at h
  rw [m] at s
  rw [g] at v1
  unfold site track
  exact ⟨⟨by omega,v1⟩,by omega⟩

theorem rest_late (c : X≤B) (s : layout B u=p++r) (l : register X u≤0)
    (w : Pending x j (last A B u.length-track A B X p) r (value true p))
    (f : ∃q,r=.bare::q) (l1 : track A B X p≤last A B u.length) (t : Nat) :
    ¬detector.fires (run x t) := by
  have h := late A u c
  have d := (full true B u).2.2
  obtain ⟨_,_,g,y,_⟩ := Wander.algebra true p r
  rw [s,y] at h
  rw [s,g] at d
  obtain ⟨q,rfl⟩ := f
  apply miss w d _ t
  unfold track at l1 ⊢
  omega

theorem altered (c : X≤B) (e : n=u.length+(v.length+1))
    (h : Pending x (position (origin A n) A B X u-1241) (last A B n-(epoch A B X u+3742))
      (after B n a.count v) b) :
    Trial x A B n (epoch A B X u+3742) (revised X u a b v) := by
  have l : (u++a.literal b::v).length=n := by rw [List.length_append,List.length_cons,e]
  obtain ⟨t,i,d⟩ := now (origin A n) A B X u (a.literal b)
  rw [show (a.literal b).act.apply (controller u)=b by cases b <;> rfl] at d
  have y : (a.literal b).count=a.count := rfl
  obtain ⟨k,f⟩ := rail_start a.count
  by_cases z : 0<revised X u a b v
  · have p := run_path A B X (u++a.literal b::v) c (by rw [updated];exact z)
    dsimp only at p
    rw [updated,l,split_path,←e,y] at p
    obtain ⟨g,m⟩ := rest_first p.1 p.2.1 p.2.2
    rw [i,d] at g
    rw [t,d] at m
    obtain ⟨w,o⟩ := residual B u a v _ z
    rw [←e] at o
    rw [o] at h
    rw [ahead,f,List.cons_append] at h g m
    have r := h.arrive g
    have a1 := found r.1 r.2
    rw [Trial,←m,Nat.add_sub_cancel_left]
    exact ⟨iff_of_true ⟨_,a1.1⟩ z,fun _ => a1⟩
  have absent : ∀s,¬detector.fires (run x s) := by
    intro s
    apply rest_late (A:=A) (j:=position (origin A n) A B X u-1241)
      c (split_layout B u (a.literal b) v) (by rw [updated];omega) _ _ _ s
    · rw [l,←e,t,d,y]
      exact h
    · rw [after,y,f,List.cons_append]
      exact ⟨_,rfl⟩
    rw [l,t]
    exact (enough (u:=u) c (by omega)).2
  exact ⟨iff_of_false (fun p => absent _ p.choose_spec) z,fun g => False.elim (z g)⟩

theorem Ready.cause (h : Ready x A B X (u++a::v)) :
    let n := (u++a::v).length
    let t := epoch A B X u+3742
    let j := position (origin A n) A B X u-1241
    run x t j=a.act.apply (controller u) ∧
    ∀b, Trial (put (run x t) j b) A B n t (revised X u a b v) := by
  have e : (u++a::v).length=u.length+(v.length+1) := by rw [List.length_append,List.length_cons]
  have g := pending h e
  exact ⟨g.raw,fun b => altered (a:=a) (u:=u) (v:=v) h.capacity e (g.set b)⟩

theorem causal (w : Bits) (u : List Job) (a : Job) (v : List Job)
    (h : First q k) (l : k<N) :
    let X := number N k (w k)
    let B := capacity N
    let n := (u++a::v).length
    let t := epoch 742 B X u+3742
    let j := position (origin 742 n) 742 B X u-1241
    let y := run (bank N q w (u++a::v)) t
    y j=a.act.apply (controller u) ∧ ∀b, Trial (put y j b) 742 B n t (revised X u a b v) :=
  (selected w (u++a::v) h l).cause (a:=a) (u:=u) (v:=v)

end Rule30.LampStop.Octave.Meter
