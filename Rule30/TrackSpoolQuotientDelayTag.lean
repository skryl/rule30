import Rule30.TrackSpoolQuotientDelayAlarm
import Rule30.Simulation

/-!
A weighted slot for each original input bit of any cyclic tag system.
All weights come from the fixed list of appendant lengths. At each
prefix the actual pulse timing represents the length of the generated
part of the queue. The unread suffix has its original data. The final
zero test is exactly emptiness after the first sweep.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Tag
open LampStop.Octave.Meter (detector)
open Ruler (frame)

variable {p : CTS.Program}

def next (i : Fin p.size) : Fin p.size := ⟨(i.val+1)%p.size,Nat.mod_lt _ p.positive⟩

def rotate (i : Fin p.size) : Nat → Fin p.size
  | 0 => i
  | n+1 => rotate (next (p:=p) i) n

def schedule (p : CTS.Program) (i : Fin p.size) : List Bool → Code
  | [] => []
  | b::w => ((p.rules i).length,b)::schedule p (next (p:=p) i) w

def weights (p : CTS.Program) (i : Fin p.size) : Nat → List Nat
  | 0 => []
  | n+1 => (p.rules i).length::weights p (next (p:=p) i) n

def writes (p : CTS.Program) (i : Fin p.size) : List Bool → List Bool
  | [] => []
  | b::w => (if b then p.rules i else [])++writes p (next (p:=p) i) w

theorem clean (i : Fin p.size) (w : List Bool) :
    (schedule p i w).map Prod.fst=weights p i w.length ∧
    (schedule p i w).map Prod.snd=w ∧ sum (schedule p i w)=(writes p i w).length := by
  induction w generalizing i with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons b w ih =>
    obtain ⟨a,c,d⟩ := ih (next (p:=p) i)
    rw [schedule,List.length_cons,weights,List.map_cons,List.map_cons,a,c,sum,d,writes,
      List.length_append]
    cases b <;> exact ⟨rfl,rfl,rfl⟩

theorem chain (i : Fin p.size) (u v : List Bool) :
    schedule p i (u++v)=schedule p i u++schedule p (rotate (p:=p) i u.length) v := by
  induction u generalizing i with
  | nil => rfl
  | cons b u ih =>
    rw [List.cons_append,schedule,ih,schedule,List.cons_append,List.length_cons,rotate]

theorem sweep (i : Fin p.size) (u v : List Bool) :
    iterateSource (@CTS.next p) ⟨i,u++v⟩ u.length=
      ⟨rotate (p:=p) i u.length,v++writes p i u⟩ := by
  induction u generalizing i v with
  | nil => simp [iterateSource,rotate,writes]
  | cons b u ih =>
    rw [List.length_cons,iterateSource,List.cons_append,writes,rotate]
    have e : CTS.next (p:=p) ⟨i,b::(u++v)⟩=
        ⟨next (p:=p) i,u++(v++(if b then p.rules i else []))⟩ := by
      cases b <;> simp [CTS.next,next,List.append_assoc]
    rw [e,ih,List.append_assoc]

def state (p : CTS.Program) (i : Fin p.size) (w : List Bool) :=
  iterateSource (@CTS.next p) ⟨i,w⟩ w.length

theorem length (i : Fin p.size) (w : List Bool) :
    (state p i w).tape.length=sum (schedule p i w) := by
  have a := sweep (p:=p) i w []
  rw [List.append_nil,List.nil_append] at a
  rw [state,a,(clean i w).2.2]

theorem local_sum (i : Fin p.size) (u v : List Bool) :
    (iterateSource (@CTS.next p) ⟨i,u++v⟩ u.length).tape.length=
      v.length+sum (schedule p i u) := by
  rw [sweep,(clean i u).2.2]
  exact List.length_append

theorem pulse (x : Row) (j : Int) (i : Fin p.size) (u v : List Bool) :
    let a := schedule p i u
    let w := schedule p i (u++v)
    let n := (iterateSource (@CTS.next p) ⟨i,u++v⟩ u.length).tape.length-v.length
    Pulse (signal x j w) (top j w-↑(width a)) (46+shift a)
      (1854+(base a+3060*(bound a-n))) := by
  dsimp only
  rw [local_sum,Nat.add_sub_cancel_left,chain]
  exact (split_run _ _ _ _).1

theorem raw (x : Row) (j : Int) (i : Fin p.size) (u v : List Bool) (b : Bool) :
    let a := schedule p i u
    let w := schedule p i (u++b::v)
    let z := signal x j w
    let m := top j w-↑(width a)
    let t := 1854+cost a
    frame z (t+905) (m-1210)=b ∧ frame z (t+1854) (m-2472)=(!b) ∧
    frame z (t+3247) (m-4341)=b := by
  dsimp only
  rw [chain,schedule]
  obtain ⟨a,s⟩ := split_run x j (schedule p i u)
    (((p.rules (rotate (p:=p) i u.length)).length,b)::
      schedule p (next (p:=p) (rotate (p:=p) i u.length)) v)
  rw [List.cons_append,Placed] at s
  exact ⟨(read a s.1.1).1,(read a s.1.1).2,Delay.raw a s.1⟩

theorem empty (i : Fin p.size) (w : List Bool) (t : Nat) :
    detector.fires (run (emptyBoard (schedule p i w)) t) ↔
      t=LampStop.Octave.Meter.Fine.date (age (schedule p i w)) ∧ CTS.halted (state p i w) := by
  rw [empty_alarm,←length,CTS.halted,List.length_eq_zero_iff]

theorem further (i : Fin p.size) (w : List Bool)
    (cmd : List LampStop.Octave.Meter.Stream.Event) :
    detector.eventually (Carry.board (schedule p i w) cmd) ↔
      0<LampStop.Octave.Meter.Stream.level true (state p i w).tape.length cmd := by
  rw [Carry.alarm,length]

end Rule30.TrackSpool.Quotient.Delay.Tag
