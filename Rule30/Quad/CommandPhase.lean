import Rule30.Quad.CommandWord

/-!
All eight instructions have the same time signature. At precisely
tick 8, the ordinary 26-site marker occurs. The suffix can be arbitrary.
-/
namespace Rule30.Quad.Command
open Motion (Left Tape)
open ReturnMemory (forward departing Out)
open Compact (driver wordOf body mark Phase progress ok blank)
open FastReturn (Agree)
open Packet (Has evolve)

variable {x : Row} {p b : Bool} {op : Op} {v : Tape} {P : Program}

def locations (op : Op) : Nat := match op with
  | .clear => 0x1243
  | .erase => 0x100124
  | .both => 0x1001243
  | .keep => 0x4110
  | .invert => 0x1000012
  | .nand => 0x4012
  | .imply => 0x102101
  | .set => 0x100001

def index (u i : Nat) := (u >>> (4*i)) % 16

def Separated (q : Motion.Script) (n u : Nat) := ∀ i : Fin n,
    let k := index u i.val
    k<n-i.val ∧ Motion.code blank (q.drop i.val) k ≠ mark k

set_option maxRecDepth 5000 in
theorem distinct (op : Op) : Separated (issue op) 8 (locations op) :=
  by cases op <;> unfold Separated <;> decide +kernel

set_option maxRecDepth 5000 in
theorem recovery : Separated recover 27 0x10102502400000000000000010 :=
  by unfold Separated;decide +kernel

theorem Separated.none {q : Motion.Script} {n u : Nat}
    (h : Separated q n u) (len : q.length=n) (i : Nat) (hi : i<n)
    (l : Left x 0 (Motion.code v (q.drop i))) : ¬Phase x := by
  let k := index u i
  have z := h ⟨_,hi⟩
  have lt : k<n-i := z.1
  have cmp : Agree v blank 0 := by intro i hi;omega
  have eq := (cmp.code_of (q.drop i)) k (by rw [List.length_drop,len];omega)
  intro a
  apply z.2
  have kp := a k (by unfold k index;omega)
  exact eq.symm.trans ((l k).symm.trans (by simpa using kp))

theorem starting (h : Input x (controller op v) p) (i : Nat) (hi : i<8) :
    ¬Phase (run x i) := by
  have a := progress (v:=sensor v) (qs:=issue op) h.left (by decide : 0<13)
    (Motion.restrict h.inputs (test _ _ _)) i (by rw [length];omega)
  exact (distinct op).none (length op) _ hi a

theorem ending (l : Left x 0 (head v)) (r : Out x 0 (!p)) (i : Nat) (hi : i<27) :
    ¬Phase (run x i) := by
  have a := progress (v:=v) (qs:=recover) l (by decide : 0<13)
    (Motion.restrict r (covered p)) i (Nat.le_of_lt hi)
  exact recovery.none rfl _ hi a

theorem Read.has (h : Read x v) : Has x (-33) 34 Adapter.sensor := by
  have z : ∀ k, Preload.Before x 1 k (Adapter.entry (driver.run (plan v))) := fun _ i _ => h i
  exact (Adapter.written (a:=Adapter.sensor) (n:=34) z).1

theorem Read.marker (h : Read x v) : Phase x := by
  intro i hi
  have p := h.has (33-i) (by omega)
  rw [show (-33:Int)+↑(33-i)= -↑i by omega] at p
  exact p.symm

private def entryIndex (i : Nat) := (0x941cc520c62 >>> (5*(i-1))) % 32

private theorem entryDiff : ∀ i : Fin 10, 0<i.val →
    let k := entryIndex i.val
    k<26 ∧ k+i.val≤33 ∧ 33-i.val-k<34-2*i.val ∧
    (evolve Adapter.sensor i.val).testBit (33-i.val-k) ≠ mark k := by decide +kernel

theorem entering (h : Read x v) (i : Nat) (pos : 0<i) (le : i<10) : ¬Phase (run x i) := by
  let k := entryIndex i
  obtain ⟨a,b,c,d⟩ := entryDiff ⟨_,le⟩ pos
  have m : k+i≤33 := b
  have z := h.has.after (m:=34-2*i) i (by omega)
  intro p
  apply d
  rw [z (33-i-k) c,show (-33:Int)+↑i+↑(33-i-k)= -↑k by omega]
  exact p _ a

private def exitIndex (b : Bool) (i : Nat) :=
  ((if b then 0x138c9f06b18b5a10629c87 else 0x138c9f06b1ea4a0e629082) >>> (5*i)) % 32

private theorem exitDiff : ∀ b : Bool, ∀ i : Fin 17,
    let k := exitIndex b i.val
    k<26 ∧ k+i.val≤37 ∧ 37-i.val-k<36-2*i.val ∧
    (evolve (wordOf b) i.val).testBit (37-i.val-k) ≠ mark k := by decide +kernel

theorem exiting (h : Loop.Live x (-23) (Adapter.sample b) (driver.run (plan v)))
    (i : Nat) (le : i<17) : ¬Phase (run x i) := by
  have e : driver.run (plan v) = Adapter.write body 14
      (Preload.rewind (wordOf false) 17 (plan v)) := by
    funext n
    rw [driver,FiniteDriver.Machine.combine,BranchLoop.rewind_run,
      FiniteDriver.Machine.delay_ok,Adapter.write]
  rw [e] at h
  obtain ⟨m,_⟩ := Adapter.written (a:=body) (n:=14) h.strip
  have source : Has x (-37) 36 (wordOf b) :=
    m.append (m:=22) (b:=state (Adapter.sample b))
      (by rw [show (-23:Int)-↑(14:Nat)+↑(14:Nat)= -23 by omega];exact h.state)
  let k := exitIndex b i
  obtain ⟨a,r,c,d⟩ := exitDiff b ⟨_,le⟩
  have lt : k+i≤37 := r
  have z := source.after (m:=36-2*i) i (by omega)
  intro p
  apply d
  rw [z (37-i-k) c,show (-37:Int)+↑i+↑(37-i-k)= -↑k by omega]
  exact p _ a

private def diff (i t : Nat) :=
  let digits := 0x100000001020000000200132222201100000001050000000300211111102021111110202111111020211111102041111110601422222011000000010100000001020000000200123544401200000002001422222011000000010100000001050000000300211111102
  (digits >>> (4*(10*i+t))) % 16

private def approx (i : Nat) :=
  Motion.code blank (if i=20 then recover else forward)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem check : ∀ i : Fin 21, ∀ t : Fin 10,
    let k := diff i.val t.val
    k<7 ∧ 21-i.val+k<26 ∧
    Motion.code (Motion.skip (approx i.val)) (forward.drop t.val) k ≠ mark (21-i.val+k) :=
  by decide +kernel

private theorem headMatch (v : Tape) (i : Nat) (hi : i<21) :
    Agree (Motion.skip (departing (head v) (20-i)))
      (Motion.skip (approx i)) 7 := by
  intro n hn
  by_cases eq : i=20
  · rw [approx,if_pos eq,show 20-i=0 by omega,departing,head]
    exact (FastReturn.Agree.code_of (v:=blank) (k:=0) (fun _ hx => by omega) recover)
      (n+1) (by rw [show recover.length=27 by rfl];omega)
  rw [approx,if_neg eq,show 20-i=19-i+1 by omega,departing,ReturnMemory.launch]
  exact (FastReturn.Agree.code_of (v:=blank) (k:=0) (fun _ hx => by omega) forward)
    (n+1) (by rw [show forward.length=10 by rfl];omega)



theorem flying (p : Left x (-21) (plan v)) (q : Out x (-21) b)
    (i t : Nat) (hi : i<21) (ht : t<10) :
    ¬ Phase (run x (10*i+t)) := by
  unfold plan at p
  rw [show 21=20-i+1+i by omega,ReturnMemory.departing_add] at p
  have y := q.advance p (ReturnMemory.departing_head (top v) _)
  have z := y.1
  rw [departing,ReturnMemory.launch] at z
  have edge := progress z (by decide : 0<13) (Motion.restrict y.2 (ok b))
    t (Nat.le_of_lt ht)
  let k := diff i t
  obtain ⟨small,lt,neq⟩ := check ⟨_,hi⟩ ⟨_,ht⟩
  have bd : k<7 := small
  have c := ((headMatch v i hi).code_of (forward.drop t)) k (by omega)
  rw [run_add]
  intro phase
  apply neq
  have e := edge k
  rw [show (-21:Int)+↑i-↑k= -↑(21-i+k) by omega] at e
  exact c.symm.trans (e.symm.trans (phase _ lt))

theorem Input.phase (h : Input x (controller op v) p) (t : Nat) (ht : t<272) :
    Phase (run x t) ↔ t=8 := by
  have at8 : Read (run x 8) v := h.run8.1
  refine ⟨?_,fun e => by rw [e];exact at8.marker⟩
  intro phase
  by_cases a : t<8
  · exact (starting h t a phase).elim
  by_cases e : t=8
  · exact e
  by_cases c : t<18
  · have u := entering at8 (t-8) (by omega) (by omega)
    rw [←run_add,Nat.add_sub_of_le (by omega)] at u
    exact (u phase).elim
  by_cases d : t<35
  · have u := exiting h.enter (t-18) (by omega)
    rw [←run_add,Nat.add_sub_of_le (by omega)] at u
    exact (u phase).elim
  by_cases f : t<245
  · have u := flying h.depart.1 h.depart.2 ((t-35)/10) ((t-35)%10) (by omega) (by omega)
    rw [←run_add,show 35+(10*((t-35)/10)+(t-35)%10)=t by omega] at u
    exact (u phase).elim
  have r := h.depart.2.advance (y:=head v) (k:=21) h.depart.1 (top v)
  rw [←run_add] at r
  have u := ending (p:=apply op p (x 7)) r.1 r.2 (t-245) (by omega)
  rw [←run_add,show 35+10*21+(t-245)=t by omega] at u
  exact (u phase).elim

theorem phase_iff (h : Input x P.wire p) (t : Nat) :
    Phase (run x t) ↔ ∃ n, t=n*272+8 := by
  have a := continuing h (t/272)
  rw [(current P (t/272)).begin] at a
  have e := a.phase (t%272) (by omega)
  rw [←run_add,show t/272*272+t%272=t by omega] at e
  rw [e]
  constructor
  · intro u
    exact ⟨t/272,by omega⟩
  rintro ⟨n,u⟩
  omega

theorem reports (h : Input x P.wire p) (t : Nat) :
    Compact.alarm.fires (run x t) ↔ ∃ n, t=n*272+8 ∧ result x n=true := by
  rw [Compact.fires,phase_iff h]
  constructor
  · rintro ⟨⟨n,rfl⟩,s⟩
    exact ⟨n,rfl,s⟩
  rintro ⟨n,rfl,s⟩
  exact ⟨⟨n,rfl⟩,s⟩

end Rule30.Quad.Command
