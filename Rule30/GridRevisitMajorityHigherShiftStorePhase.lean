import Rule30.GridRevisitMajorityHigherShiftStorePair

/-!
Static phase calibration for the two-output instructions.
At release the correction is 11. The ordinary carrier supplies
00, 00, 00, 11 repeatedly, without any additional program.
-/
namespace Rule30.Grid.Revisit.Majority.Higher.Shift.Store.Fan
open Transit.Wake
open Carrier (ray Agree)
open Arithmetic (Tape)
open Diagonal.Packets (readAt)
open LampStop.Borrow (Reads)
set_option maxHeartbeats 3000000
set_option Elab.async false

variable {n m t u : Nat} {v : Tape} {x : Row} {b : Bool}

theorem aligned (e : 4∣n) (v : Tape) (u : Nat) :
    ∃q : Nat,Agree 30 (pattern n 0 v u) (ray Chart.sample (4*q)) := by
  have l : wait (clock 0)≤offset n 0 v u := Transit.Wake.late _ _ _
  have g : 16*30≤wait (clock 0) := by decide +kernel
  let z := n+1+7+4*offset n 0 v u
  obtain ⟨s,h⟩ := Nat.exists_eq_add_of_le (show 16*30≤z by unfold z;omega)
  obtain ⟨r,a⟩ := (Chart.converge seed.mark 30 (by decide)).after s
  rw [←h,Nat.zero_add] at a
  obtain ⟨d,p⟩ : 4∣z+4*r := by unfold z;omega
  rw [p] at a
  exact ⟨d,a⟩

theorem correct (e : 4∣n) (v : Tape) (g : u%8=6) : correction n 0 v u=true := by
  obtain ⟨q,h⟩ := aligned e v u
  have f := h.after u
  rw [←Carrier.add Chart.sample] at f
  rw [correction,Chart.addresses.1,←later,h _ (by decide),f _ (by decide),
    Chart.pass30 (4*q+u) (by omega),show 4*q+u+214094=4*q+4+8*((u+214090)/8) by omega,
    (Chart.firstRail.double.multiple _).repeat _ _ (by decide),Chart.firstRail.flip]
  simp

theorem plain (h : Stored x n 0 v u b) (e : 4∣n) : Agree 29 (ray x n) Chart.sample := by
  obtain ⟨q,a⟩ := aligned e v u
  have z := h.earlier
  rw [Chart.addresses.1] at z
  intro j l
  rw [z j (by omega),a _ (by omega)]
  exact (Chart.firstRail.before.multiple q) _ (by omega)

theorem round (t : Nat) {j : Int} (l : j≤29) :
    ray Chart.sample t j=ray Chart.sample (t%4) j := by
  have a := (Chart.firstRail.before.multiple (t/4)).repeat (t%4) j (by omega)
  rw [Nat.mod_add_div] at a
  exact a

private theorem beats : ∀j : Fin 128,
    ((Chart.packed (j.val%4)).testBit 26,(Chart.packed (j.val%4)).testBit 27)=
      hold[j.val]'(by rw [held];exact j.isLt) := by decide +kernel

theorem flowing (h : Stored x n 0 v u b) (e : 4∣n) :
    Reads (run x n) (29-↑n-1) 0 hold := by
  intro t l
  have g := (plain h e).after t
  rw [←Carrier.add] at g
  have c (j : Int) (f : j≤29) :
      run (run x n) t (j-↑n-↑t)=ray Chart.sample (t%4) j := by
    rw [←run_add,show j-↑n-↑t=j-↑(n+t:Nat) by omega,←round t f]
    exact g j f
  have a := beats ⟨t,by rw [held] at l;exact l⟩
  dsimp only at a
  rw [Chart.bit,Chart.bit] at a
  rw [Nat.zero_add,readAt,show 29-↑n-1-↑t-1=(27:Int)-↑n-↑t by omega,
    show 29-↑n-1-↑t=(28:Int)-↑n-↑t by omega,c _ (by decide),c _ (by decide)]
  exact a

theorem follows (h : Stored x n 0 v u b) (e : 4∣n) (d : 4∣t) :
    Agree 29 (ray x (n+128)) (ray Chart.sample t) := by
  have g := (plain h e).after 128
  rw [←Carrier.add] at g
  intro j l
  rw [g _ l,round _ l,round t l,show t%4=128%4 by omega]

end Rule30.Grid.Revisit.Majority.Higher.Shift.Store.Fan
