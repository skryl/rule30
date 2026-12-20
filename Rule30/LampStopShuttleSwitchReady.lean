import Rule30.LampStopShuttleSwitch

/-!
An arbitrary trit stream remains fully well formed after the two
leading swap commands and a single-cell cursor comparison. Neither
the command nor its successor needs to be the final packet.
-/
namespace Rule30.LampStop.Shuttle.Switch
open Packet Plan.Packed TritLatch
set_option Elab.async false
set_option maxHeartbeats 2300000

def lead (d : Fin 3) (w : Nat → Fin 3) := Machine.stream [d,0] w
def two := lead 0

structure Primer (d s : Fin 3) (p : Bool) : Prop where
  sends : trit.act d s=stateBit p
  extra : ∀{x : Row},Has x (-105) 342 (trit.prepend d (trit.state s)) →
    Has (run x 216) 111 17 (Sail.extended p)

theorem aa (p : Bool) : Primer 0 (stateBit p) (!p) := by
  refine ⟨by cases p <;> rfl,?_⟩
  intro x h
  apply Sail.extra
  rw [Sail.entering,Bool.not_not]
  exact h

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 18000 in
set_option exponentiation.threshold 400 in
theorem ba : Primer 1 (stateBit false) false := by
  refine ⟨rfl,?_⟩
  intro x h
  have a : check (Sail.extended false) 17 342
      (trit.prepend 1 (trit.state (stateBit false)))
      (Sail.widths 342 (trit.prepend 1 (trit.state (stateBit false))) 72)=true := by decide +kernel
  have e := h.checked a
  rw [Sail.sizes] at e
  exact e

def altered (x : Row) (j : Int) := flip (run x 218) (j+116)
def exitRow (x : Row) (j : Int) := run (altered x j) 214

variable {x : Row} {j : Int} {p : Bool} {d s : Fin 3} {w : Nat → Fin 3}

theorem Primer.second (r : Primer d s p) (h : trit.Ready x (j+220) s (lead d w)) :
    Has (run x 216) (j-216) 343 (Sail.entire p) := by
  have first : Has x (j-106) 342 (trit.prepend d (trit.state s)) := by
    have a : Has x (j-106) 326 (trit.command d) := by
      rw [show j-106=trit.start (j+220) 0 by
        change _=j+220-326*(0+1);omega]
      exact h.tape 0
    exact a.append (m:=16) (b:=trit.state s) (by
      rw [show j-106+↑(326:Nat)=j+220 by omega]
      exact h.reg)
  have q := r.extra (viewHas (j-1) (-105)
    (by rw [show j-1+ -105=j-106 by omega];exact first))
  rw [viewRun] at q
  have a := unview q
  rw [show j-1+111=j+110 by omega] at a
  have b : Has (run x 216) (j-216) 326 (trit.command 0) := by
    rw [show j-216=trit.start (j+220+↑trit.ticks-↑trit.width) 0 by
      change _=j+220+216-326-326*(0+1);omega]
    exact (h.next trit_valid).tape 0
  exact b.append (b:=Sail.extended p) (m:=17) (by
    rw [show j-216+↑(326:Nat)=j+110 by omega]
    exact a)

theorem second (h : trit.Ready x (j+220) (stateBit p) (two w)) :
    Has (run x 216) (j-216) 343 (Sail.entire (!p)) := (aa p).second h

theorem Primer.normal (r : Primer d s p) (h : trit.Ready x (j+220) s (lead d w)) :
    trit.Ready (run x 432) j (stateBit (!p)) w := by
  have q := Machine.Ready.execute (u:=[d,0]) h trit_valid
  rw [show trit.position (j+220) ([d,0]:Commands).length=j by
        change j+220+2*((216:Int)-326)=_;omega,
      show trit.execute s [d,0]=stateBit (!p) by
        change trit.act 0 (trit.act d s)=_
        rw [r.sends];cases p <;> rfl] at q
  exact q

theorem normal (h : trit.Ready x (j+220) (stateBit p) (two w)) :
    trit.Ready (run x 432) j (stateBit p) w := by
  simpa only [Bool.not_not] using (aa p).normal h

theorem cursor (h : trit.Ready x (j+220) (stateBit p) (two w)) :
    run x 218 (j+116)=p := by
  have a := (release (second h)).1
  rw [←run_add,Bool.not_not] at a
  exact a

theorem Primer.west (r : Primer d s p) (h : trit.Ready x (j+220) s (lead d w))
    (t : Nat) (l : t≤214) (i : Int) (a : i<j-214+↑t) :
    run (altered x j) t i=run x (218+t) i := by
  have v := (release (r.second h)).2.1 t l i a
  rw [←run_add,←run_add] at v
  exact v

theorem west (h : trit.Ready x (j+220) (stateBit p) (two w))
    (t : Nat) (l : t≤214) (i : Int) (a : i<j-214+↑t) :
    run (altered x j) t i=run x (218+t) i := (aa p).west h t l i a

theorem Primer.alternate (r : Primer d s p) (h : trit.Ready x (j+220) s (lead d w)) :
    trit.Ready (exitRow x j) j (stateBit p) w := by
  constructor
  · have a := (release (r.second h)).2.2
    rw [←run_add x 216 2] at a
    exact a
  intro k i l
  have endAt : trit.start j k+↑i<j-214+↑(214:Nat) := by
    change j-326*(↑k+1)+↑i<_
    change i<326 at l
    omega
  rw [exitRow,r.west h 214 (by decide) _ endAt]
  exact (r.normal h).tape k i l

theorem alternate (h : trit.Ready x (j+220) (stateBit p) (two w)) :
    trit.Ready (exitRow x j) j (stateBit (!p)) w := (aa p).alternate h

end Rule30.LampStop.Shuttle.Switch
