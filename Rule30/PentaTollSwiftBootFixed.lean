import Rule30.PentaTollSwiftBootTransit

/-! A single fixed installation and detector. After the finite
initial echo train, each western lamp has a fixed schedule of
three register dates. The only hypothesis is the actual arrival
of the live echoes at site 220. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot
open Literal (Token)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

variable {w : List Token}

theorem register (a : Initial w) (h : Transit w (armed w)) (k r : Nat) (l : r<3) :
    run (armed w) (length*(3*k+r)) 4=source w (armed w) k := by
  have b := (equivalent a (loaded w)).mp ((transfer w).mp h) (delay w+k) (by omega) r l
  rw [origin,restart,←run_add,time,←Nat.mul_add,span,cutoff,
    show 3*(Nine.fixed.period/3+delay w)+(3*k+r)=3*(Nine.fixed.period/3+(delay w+k))+r by omega]
  exact b

theorem returns (a : Initial w) (h : Transit w (armed w)) (i r : Nat) (l : r<3) :
    run (armed w) (length*(3*(count w+i)+r)) 4=voice (armed w) i := by
  rw [register a h _ _ l,source,if_neg (by omega),Nat.add_sub_cancel_left]

theorem aligned (w : List Token) :
    count w=3*Nine.fixed.period+24*(Nine.fixed.period*w.length) := by
  unfold count width delay
  omega

theorem regular (w : List Token) (i : Nat) : listen (count w+i)=listen i := by
  have b (k : Nat) : listen (i+Nine.fixed.period/3*k)=listen i := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ,←Nat.add_assoc,shift,ih]
  rw [aligned,show 3*Nine.fixed.period+24*(Nine.fixed.period*w.length)+i=
      i+Nine.fixed.period/3*(9+72*w.length) by
    have := Nine.fixed.aligned
    rw [Nat.mul_add,←Nat.mul_assoc _ 72,
      show Nine.fixed.period/3*72=24*Nine.fixed.period by omega,Nat.mul_assoc]
    omega,b]

theorem ongoing (h : Transit w (armed w)) (i : Nat) (b : listen i=true) :
    run (armed w) (417222*(count w+i)-344) 220=voice (armed w) i := by
  rw [h _ (by rw [regular,b]),source,if_neg (by omega),Nat.add_sub_cancel_left]

theorem fixedStation (p : Two.CM.Table) (σ : Two.CM.State)
    (h : Transit (encode p σ) (armed (encode p σ))) :
    let w := encode p σ
    let x := setup.row (patch w)
    (∀i r,r<3 → run x (length*(3*(count w+i)+r)) 4=voice x i) ∧
    (∀t,sparse (run x) t ↔ plate.fires (run x t)) ∧
    (plate.eventually x ↔ Two.CM.Terminates p σ) ∧
    ((∀n,∃t,n≤t ∧ sparse (run x) t) ↔ Two.CM.Terminates p σ) := by
  let w := encode p σ
  obtain ⟨_,sensor,alarm,late⟩ := reduction p σ ((transfer w).mp h)
  have rep : (∀n,∃t,n≤t ∧ sparse (run (armed w)) t) ↔ Two.CM.Terminates p σ := by
    constructor
    · intro z
      obtain ⟨t,_,b⟩ := z 0
      have u := (readout w t).mp b
      rw [restart,←run_add] at u
      exact alarm.mp ⟨_,u⟩
    intro z n
    obtain ⟨t,l,b⟩ := late.mpr z (time w+n)
    refine ⟨t-time w,by omega,(readout w _).mpr ?_⟩
    rw [restart,←run_add,Nat.add_sub_of_le (by omega)]
    exact (sensor t).mp b
  refine ⟨returns (Literal.initial p σ) h,readout w,?_,rep⟩
  constructor
  · rintro ⟨t,b⟩
    change plate.fires (run (armed w) t) at b
    rw [restart,←run_add] at b
    exact alarm.mp ⟨_,b⟩
  intro z
  obtain ⟨t,_,b⟩ := rep.mpr z 0
  exact ⟨t,(readout w t).mp b⟩

end Rule30.Penta.Toll.Swift.Hold.Boot
