import Rule30.LampStopPlatePilot

/-! The moving live bit reaches site 23. The last 22 ticks convert
it to a canonical trit. From then on the detector at sites −6 to 1
reads the complementary bit once per period. The comparison covers
every earlier tick as well. -/
namespace Rule30.LampStop.Plate.Pilot
open Packet TritLatch
open HiddenTile.Ivy.Fifo (Word)
open Shuttle.Switch (Live patch shift patchShift patchAfter patchOnly)
set_option Elab.async false
set_option maxHeartbeats 2700000

variable {x : Row} {b : Bool} {u : Commands}

theorem ready (h : Live x (state b) (1::u)) :
    Has x (origin u.length-216) 342 (seed b) := by
  have e := present (a:=false) h
  rw [show origin (u.length+1)-326=origin u.length-216 by unfold origin;omega] at e
  exact e

theorem liveBit (h : Live x (state b) (1::u)) :
    let j := site u.length
    run x 192 j=false ∧ run x 193 j=false ∧ run x 194 j=b := by
  have e := fresh (ready h)
  rw [show origin u.length-216+238=site u.length by unfold site;omega] at e
  exact e

theorem ordinary (h : Live x (state b) (1::u)) :
    Live (run x 216) (stateBit (!b)) u := by
  have q := Live.skip (u:=[1]) (v:=u) h
  rw [show trit.execute (state b) [1]=stateBit (!b) by cases b <;> rfl] at q
  exact q

theorem after (h : Live x (state b) (1::u)) :
    Live (path x u.length 216) (stateBit b) u := by
  have e := alternate (ready h)
  rw [show origin u.length-216+238=site u.length by unfold site;omega,Int.sub_add_cancel] at e
  apply recover (ordinary h)
  · rw [path,patch,if_neg (by decide)]
    exact e
  intro i l
  rw [path,patch,if_neg (by decide),Shuttle.Switch.unchanged _ _ _ _ (by unfold site;omega),
    ←run_add,Nat.add_sub_of_le (by decide)]

theorem prior (h : Live x (state b) (1::u)) (t : Nat) (e : t<216) :
    ¬pulse.fires (path x u.length t) := by
  intro a
  apply h.quiet t (by rw [List.length_cons];omega)
  intro i
  have q := a i
  rw [path,patch] at q
  split at q
  · exact q
  have : i.val<8 := i.isLt
  change run _ _ (-6+↑i.val)=_ at q
  rw [Shuttle.Switch.unchanged _ _ _ _ (by unfold site origin;omega),
    ←run_add,Nat.add_sub_of_le (by omega)] at q
  exact q

def gate (P : Word) (l : Nat) := 216*(pitch P*l+3)
def tick (P : Word) (l : Nat) := gate P l+194
def changed (x : Row) (P : Word) (l : Nat) := patch x (tick P l) 23

theorem endGate (P w : Word) :
    Live (run ((code P).row w) (gate P w.length)) (state (decide (scan false 2 w≠2))) [1] := by
  have a : Live ((code P).row w) 2 ((program P false w++[1,2,0])++[1]) := by
    rw [List.append_assoc];exact loaded _ _
  have d := a.skip
  have k : ∀s : Fin 3,trit.execute s [1,2,0]=state (decide (s≠2)) := by decide +kernel
  rw [Machine.execute_append,acts,k,List.length_append,length] at d
  exact d

theorem mark (P w : Word) :
    let x := (code P).row w
    let t := tick P w.length
    run x (t-2) 23=false ∧ run x (t-1) 23=false ∧
      (run x t 23=true ↔ ¬clear w) := by
  have q := liveBit (endGate P w)
  dsimp only at *
  rw [←run_add,←run_add,←run_add,show site ([]:Commands).length=23 from rfl] at q
  rw [tick,show gate P w.length+194-2=gate P w.length+192 by omega,
    show gate P w.length+194-1=gate P w.length+193 by omega,
    q.1,q.2.1,q.2.2,decide_eq_true_eq,Ne,silent,eq_self,true_and]
  simp only [true_and]

theorem train (P w : Word) (t : Nat) :
    pulse.fires (changed ((code P).row w) P w.length t) ↔
      date P w.length≤t ∧ (t-date P w.length)%17=0 ∧ ¬clear w := by
  have e := endGate P w
  have clock : date P w.length=gate P w.length+216+21 := by unfold date width gate;omega
  by_cases d : t<gate P w.length
  · rw [changed,patch,if_pos (by unfold tick;omega),Plate.train]
    simp only [show ¬date P w.length≤t by omega,false_and]
  have z : changed ((code P).row w) P w.length t=
      path (run ((code P).row w) (gate P w.length)) 0 (t-gate P w.length) := by
    have a := congrFun (patchShift ((code P).row w) 194 23 (gate P w.length))
      (t-gate P w.length)
    rw [shift,Nat.add_sub_of_le (by omega)] at a
    exact a
  rw [z]
  by_cases c : t-gate P w.length<216
  · exact iff_of_false (prior e _ c) (by intro h;omega)
  have q := (after e).alarm (p:=decide (scan false 2 w≠2)) rfl (t-gate P w.length-216)
  have r := patchAfter (run ((code P).row w) (gate P w.length)) 194 (site 0) 216 (by decide)
  rw [path,show ([]:Commands).length=0 from rfl,←r,shift,Nat.add_sub_of_le (by omega),
      decide_eq_true_eq,Ne,silent,eq_self,true_and,Nat.mul_zero,Nat.zero_add,
      Nat.sub_sub,Nat.sub_sub,←clock,
      show 21≤t-(gate P w.length+216) ↔ date P w.length≤t by omega] at q
  exact q

end Rule30.LampStop.Plate.Pilot
