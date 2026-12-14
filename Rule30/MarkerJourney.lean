import Rule30.MarkerProgram

/-!
The trajectory of the first stationary switch. This includes first
contact at the moving detector, all the intermediate samples on the
two legs and quietness between handoff and the stationary deadline.
-/
namespace Rule30.Marker.Slots
open Motion RightMemory
open FastReturn (alarm)

variable {s : Nat → Bool} {n : Nat}

theorem First.approach (h : First s n) :
    Same (track s) plain (launch (distance n)) := by
  rw [show launch (distance n)= -(near n:Int) by unfold launch distance near;omega]
  exact h.before

theorem First.outbound (h : First s n) (i : Nat) (hi : i≤distance n) :
    run (track s) (10*i+2) (↑i+1)=false :=
  intact plain_ready h.approach i hi

private theorem first_six (v : Tape) (i : Fin 6) :
    ReturnMemory.reverseAt v i.val=(3:Nat).testBit i.val := by
  by_cases lt : i.val<5
  · rw [lead _ _ lt]
    have e : ∀ r : Fin 5, col r.val 0=(3:Nat).testBit r.val := by decide +kernel
    exact e ⟨_,lt⟩
  have e := packed v 0 (by decide)
  rw [show i.val=5 by omega]
  exact e

theorem First.moving (h : First s n) :
    seen (track s) (10*distance n) ∧ ∀ t : Nat, t<10*distance n → ¬seen (track s) t := by
  refine ⟨?_,Marker.silent plain_ready h.approach⟩
  intro i
  have p := (ReturnMemory.Travel.outbound (FastReturn.launch (distance n) (rounds n) true)
    (distance n) (Nat.le_refl _)).controller
  rw [origin,Int.zero_add,Nat.sub_self,ReturnMemory.route,ReturnMemory.departing,
    ReturnMemory.arriving] at p
  rw [show 10*distance n/10=distance n by omega,h.band.later _ _ (by unfold distance far;omega),
    armed,p]
  exact first_six _ _

theorem First.inbound (h : First s n) (i : Nat) (hi : i≤rounds n) :
    run (track s) (10*distance n+20+10*i) (6*↑(rounds n)-6*(i:Int)+1)=true := by
  rw [h.band.later _ _ (by unfold distance far;omega)]
  exact (FastReturn.launch (distance n) (rounds n) true).inbound i hi

theorem First.after (h : First s n) (t : Nat) (ht : 10*distance n+20≤t)
    (early : t≤deadline n) : alarm.fires (run (track s) t) ↔ t=deadline n := by
  have agree : alarm.fires (run (track s) t) ↔ alarm.fires (run (armed n) t) := by
    unfold Detector.fires
    apply forall_congr'
    intro i
    rw [h.band.later t _ (by change -(far n:Int)-1+↑t< -14+(i.val:Int)
                             unfold far deadline at *;omega)]
  have eq := (FastReturn.launch (distance n) (rounds n) true).handoff.reports
    (t-FastReturn.delay (distance n))
  rw [←run_add,Nat.add_sub_of_le (show FastReturn.delay (distance n)≤t from ht)] at eq
  rw [agree,armed,eq]
  unfold FastReturn.delay distance deadline at *
  constructor
  · intro a; omega
  intro a
  refine ⟨by omega,?_,rfl⟩
  rw [show t-(10*(6*rounds n+8)+20)-10*rounds n=0 by omega]

theorem First.possible (h : First s n) (t : Nat) (early : t<deadline n)
    (fire : alarm.fires (run (track s) t)) :
    near n-14≤t ∧ t<10*distance n+20 := by
  by_cases late : 10*distance n+20≤t
  · have := (h.after t late (by omega)).mp fire
    omega
  by_cases soundless : t+14<near n
  · exact (h.window.2 t soundless fire).elim
  omega

end Rule30.Marker.Slots
