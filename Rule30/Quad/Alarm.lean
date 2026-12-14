import Rule30.Quad.Phase
import Rule30.Quad.Relay

/-!
One fixed 27-cell detector distinguishes the positive samples on
the 272-tick stationary loop. The first report for the fresh-cell
example is exactly tick 1123.
-/
namespace Rule30.Quad.Compact
open Station (Ready)
open ReturnMemory (Out departing forward)
open FastReturn (Agree)
open Motion (Left)

private def diff (i t : Nat) :=
  let digits := 0x100000001020000000200132222201100000001050000000300211111102021111110202111111020211111102041111110601422222011000000010100000001020000000200123544401200000002001422222011000000010100000001050000000300211111102
  (digits >>> (4*(10*i+t))) % 16

private def approx (i : Nat) :=
  Motion.code blank (if i=20 then Probe.expose else forward)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem check : ∀ i : Fin 21, ∀ t : Fin 10,
    let k := diff i.val t.val
    k<7 ∧ 21-i.val+k<26 ∧
    Motion.code (Motion.skip (approx i.val)) (forward.drop t.val) k ≠ mark (21-i.val+k) :=
  by decide +kernel

private theorem headMatch (i : Nat) (hi : i<21) :
    Agree (Motion.skip (departing (Station.wire processor) (20-i)))
      (Motion.skip (approx i)) 7 := by
  intro n hn
  by_cases eq : i=20
  · rw [approx,if_pos eq,show 20-i=0 by omega,departing,←Station.fixed]
    exact (FastReturn.Agree.code_of (v:=blank) (k:=0) (fun _ hx => by omega) Probe.expose)
      (n+1) (by rw [show Probe.expose.length=35 by rfl];omega)
  rw [approx,if_neg eq,show 20-i=19-i+1 by omega,departing,ReturnMemory.launch]
  exact (FastReturn.Agree.code_of (v:=blank) (k:=0) (fun _ hx => by omega) forward)
    (n+1) (by rw [show forward.length=10 by rfl];omega)

variable {x : Row} {b : Bool}

private theorem flying (p : Left x (-21) plan) (q : Out x (-21) b)
    (i t : Nat) (hi : i<21) (ht : t<10) :
    ¬ Phase (run x (10*i+t)) := by
  unfold plan at p
  rw [show 21=20-i+1+i by omega,ReturnMemory.departing_add] at p
  have y := q.advance p (ReturnMemory.departing_head (Station.head _) _)
  have z := y.1
  rw [departing,ReturnMemory.launch] at z
  have edge := progress z (by decide : 0<13) (Motion.restrict y.2 (ok b))
    t (Nat.le_of_lt ht)
  let k := diff i t
  obtain ⟨small,lt,neq⟩ := check ⟨_,hi⟩ ⟨_,ht⟩
  have bd : k<7 := small
  have c := ((headMatch i hi).code_of (forward.drop t)) k (by omega)
  rw [run_add]
  intro phase
  apply neq
  have e := edge k
  rw [show (-21:Int)+↑i-↑k= -↑(21-i+k) by omega] at e
  exact c.symm.trans (e.symm.trans (phase _ lt))

theorem phase_one (h : Ready x processor b) (t : Nat) (ht : t<272) :
    Phase (run x t) ↔ t=35 := by
  have left := h.left
  rw [←Station.fixed] at left
  have at35 : AtRead (run x 35) := (Probe.ready left h.data).1
  refine ⟨?_,fun e => by rw [e];exact at35.marker⟩
  intro phase
  by_cases a : t<35
  · exact (exposing h t a phase).elim
  by_cases e : t=35
  · exact e
  by_cases c : t<45
  · have u := entering at35 (t-35) (by omega) (by omega)
    rw [←run_add,Nat.add_sub_of_le (by omega)] at u
    exact (u phase).elim
  by_cases d : t<62
  · have u := exiting h.enter (t-45) (by omega)
    rw [←run_add,Nat.add_sub_of_le (by omega)] at u
    exact (u phase).elim
  have u := flying h.depart.1 h.depart.2 ((t-62)/10) ((t-62)%10) (by omega) (by omega)
  rw [←run_add,show 45+processor.ticks=62 by rfl,show 62+(10*((t-62)/10)+(t-62)%10)=t by omega] at u
  exact (u phase).elim

theorem phase_iff (h : Ready x processor b) (t : Nat) :
    Phase (run x t) ↔ ∃ k, t=k*272+35 := by
  have a := phase_one (h.forever (t/272)) (t%272) (by omega)
  rw [←run_add,period,show t/272*272+t%272=t by omega] at a
  rw [a]
  constructor
  · intro h
    exact ⟨t/272,by omega⟩
  · rintro ⟨k,h⟩
    omega

def alarm : Detector :=
  ⟨-25,List.ofFn (fun i : Fin 27 => if i.val=26 then true else mark (25-i.val)),by simp⟩

theorem fires : alarm.fires x ↔ Phase x ∧ x 1=true := by
  constructor
  · intro h
    refine ⟨?_,h ⟨26,by simp [alarm]⟩⟩
    intro i hi
    have e := h ⟨25-i,by simp [alarm];omega⟩
    simp only [alarm,List.get_eq_getElem,List.getElem_ofFn,if_neg (by omega : 25-i≠26),
      show 25-(25-i)=i by omega,show (-25:Int)+↑(25-i)= -↑i by omega] at e
    exact e
  rintro ⟨p,q⟩ i
  have h := i.isLt
  simp only [alarm,List.length_ofFn] at h
  simp only [alarm,List.get_eq_getElem,List.getElem_ofFn]
  split
  · rename_i eq
    rw [eq]
    exact q
  rw [show (-25:Int)+↑i.val= -↑(25-i.val:Nat) by omega]
  exact p _ (by omega)

theorem reports (h : Ready x processor b) (t : Nat) :
    alarm.fires (run x t) ↔ ∃ k, t=k*272+35 ∧ Probe.event (run x (k*272)) 0=true := by
  rw [fires,phase_iff h]
  constructor
  · rintro ⟨⟨k,rfl⟩,s⟩
    rw [run_add] at s
    exact ⟨k,rfl,(h.forever k).read.symm.trans s⟩
  rintro ⟨k,rfl,s⟩
  exact ⟨⟨k,rfl⟩,by rw [run_add];exact (h.forever k).read.trans s⟩

end Rule30.Quad.Compact
