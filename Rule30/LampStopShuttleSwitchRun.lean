import Rule30.LampStopShuttleSwitchReady

/-!
A finite program with its actual controller and an arbitrary
unobserved continuation beyond the trit. Restart the invariant at
any command boundary. The left controller is in phase again after
each whole packet. A changed cursor can also restart the invariant.
-/
namespace Rule30.LampStop.Shuttle.Switch
open Packet TritLatch
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 2700000

structure Live (x : Row) (s : Fin 3) (u : Commands) : Prop where
  control : Controller x (216*u.length) 0
  copy : ∃ y,Same x y (216*u.length) ∧ trit.Ready y (origin u.length) s (future u)

variable {x y : Row} {s : Fin 3} {u v : Commands} {p : Bool} {m : Nat} {i j : Int}

theorem start (f : Loader) (bs : Word) : Live ((encoding f).row bs) (f bs).1 (f bs).2 :=
  ⟨controls _ _,_,carries _ _,prepared _ _⟩

private theorem repeatBack (k t d : Nat) : back (216*k+t) d=back t d := by
  induction d generalizing t with
  | zero => rfl
  | succ d ih =>
    funext i
    rw [back,back,Nat.add_assoc,ih]
    rw [phasePair,phasePair,show (216*k+t)%12=t%12 by omega]

theorem Live.skip (h : Live x s (u++v)) :
    Live (run x (216*u.length)) (trit.execute s u) v := by
  obtain ⟨y,a,b⟩ := h.copy
  have l : 216*u.length≤216*(u++v).length := by rw [List.length_append];omega
  have e : 216*(u++v).length-216*u.length=216*v.length := by rw [List.length_append];omega
  have c := follows h.control a (approaches _ b) l
  have d := a.run l
  rw [e] at c d
  rw [future,Machine.stream_append] at b
  have g := b.execute trit_valid
  have pos : trit.position (origin (u++v).length) u.length=origin v.length := by
    change origin (u++v).length+(u.length:Int)*((216:Int)-326)=_
    rw [List.length_append,show (216:Int)-326= -110 by decide]
    unfold origin;omega
  rw [pos,show trit.ticks=216 from rfl] at g
  refine ⟨?_,run y (216*u.length),d,g⟩
  intro i
  rw [c i,←repeatBack u.length 0,Nat.add_zero]

theorem Live.alarm (h : Live x s u) (a : trit.execute s u=stateBit p) (t : Nat) :
    pulse.fires (run x t) ↔ 216*u.length+21≤t ∧ (t-(216*u.length+21))%17=0 ∧ p=true := by
  obtain ⟨_,g,v⟩ := h.copy
  exact delivers h.control g v ((trit.advance_execute _ _ _).trans a) t

theorem unchanged (x : Row) (z : Int) (t : Nat) (i : Int) (l : i+↑t<z) :
    run (flip x z) t i=run x t i := by
  induction t generalizing i with
  | zero => rw [run,run,flip,if_neg (by omega)]
  | succ t ih =>
    rw [run,run,step,step,ih (i-1) (by omega),ih i (by omega),ih (i+1) (by omega)]

private theorem congruent (h : Same x y m) (z : Int) : Same (flip x z) (flip y z) m := by
  intro i l
  rw [flip,flip,h _ l]

theorem Live.dispatch {d : Fin 3} (h : Live x s (d::0::u)) (r : Primer d s p)
    (l : 1≤u.length) :
    Live (exitRow x (origin u.length)) (stateBit p) u := by
  obtain ⟨y,a,b⟩ := h.copy
  have e : origin (d::0::u).length=origin u.length+220 := by
    rw [List.length_cons,List.length_cons];unfold origin;omega
  rw [e,show future (d::0::u)=lead d (future u) from Machine.stream_append [d,0] u _] at b
  have q := r.alternate (w:=future u) b
  have bound : 216*(d::0::u).length=216*u.length+432 := by
    rw [List.length_cons,List.length_cons];omega
  rw [bound] at a
  have t := (congruent (a.run (t:=218) (by omega)) (origin u.length+116)).run
    (t:=214) (by omega)
  rw [show 216*u.length+432-218-214=216*u.length by omega] at t
  have c := (Live.skip (u:=[d,0]) (v:=u) h).control
  refine ⟨?_,_,t,q⟩
  intro i
  rw [exitRow,altered,unchanged _ _ _ _ (by unfold origin;omega),←run_add]
  exact c i

theorem Live.cross (h : Live x (stateBit p) (0::0::u)) (l : 2≤u.length) :
    Live (exitRow x (origin u.length)) (stateBit (!p)) u := h.dispatch (aa p) (by omega)

theorem Live.pin {d : Fin 3} (h : Live x s (d::0::u)) (r : Primer d s p) :
    let j := origin u.length+116
    run x 216 j=false ∧ run x 217 j=false ∧ run x 218 j=(!p) := by
  obtain ⟨y,a,b⟩ := h.copy
  have e : origin (d::0::u).length=origin u.length+220 := by
    rw [List.length_cons,List.length_cons];unfold origin;omega
  rw [e,show future (d::0::u)=lead d (future u) from Machine.stream_append [d,0] u _] at b
  have f := r.second (w:=future u) b
  have q := (release f).1
  rw [←run_add] at q
  have g := f 332 (by decide)
  have t := f.after (m:=341) 1 (by decide) 331 (by decide)
  rw [←run_add] at t
  rw [show (Sail.entire p).testBit 332=false by cases p <;> decide +kernel,
      show origin u.length-216+↑(332:Nat)=origin u.length+116 by omega] at g
  rw [show (evolve (Sail.entire p) 1).testBit 331=false by cases p <;> decide +kernel,
      show origin u.length-216+↑(1:Nat)+↑(331:Nat)=origin u.length+116 by omega] at t
  rw [List.length_cons,List.length_cons] at a
  have eq (k : Nat) (l : k≤218) := (a.run (t:=k) (by omega)) (origin u.length+116)
    (by unfold origin;omega)
  dsimp only
  rw [eq 216 (by decide),eq 217 (by decide),eq 218 (by decide)]
  exact ⟨g.symm,t.symm,q⟩

theorem Live.generated (h : Live x (stateBit p) (0::0::u)) :
    let j := origin u.length+116
    run x 216 j=false ∧ run x 217 j=false ∧ run x 218 j=p := by
  simpa only [Bool.not_not] using h.pin (aa p)

end Rule30.LampStop.Shuttle.Switch
