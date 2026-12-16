import Rule30.PentaTollSwiftBootStream

/-! The shorter patch uses exactly one initial period per input
symbol. A single register observation every 417,222 ticks is the
entire conditional copying requirement. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Short
open Literal (Token)
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

theorem writes (w : List Token) :
    (Triad.read Universal.program false w).out=
      Eye.record Nine.fixed.target (voice (trial w)) 0 (3*n w) := by
  let u := Nine.Repeat.unit Station.template.s
  have t := (consistent u (menu w) (loaded w)).sweep 0 (n w)
  have b : (flow u (menu w) (board w)).got 0 (n w)=w := firstWord w _
  have c : (flow u (menu w) (board w)).phase 0=false := rfl
  dsimp only at t
  rw [b,c,Nat.zero_add,Nat.mul_zero] at t
  refine t.2.1.trans (Nine.Code.record_eq Nine.fixed.target ?_)
  intro k l
  change k<3*n w at l
  have r := origin w k
  rw [source,if_pos l] at r
  exact r.symm

theorem detector (w : List Token) (t : Nat) :
    sparse (run (armed w)) t ↔ plate.fires (run (armed w) t) := by
  rw [restart]
  simpa only [sparse,Nat.add_assoc,run_add _ (length*n w)] using
    ((loaded w).every (length*n w+t)).1

theorem fixedStation (p : Two.CM.Table) (σ : Two.CM.State)
    (h : Match (encode p σ) (armed (encode p σ))) :
    let w := encode p σ
    let x := setup.row (patch w)
    (∀k r,r<3 → run x (length*(3*(3*n w+k)+r)) 4=voice x k) ∧
    (∀t,sparse (run x) t ↔ plate.fires (run x t)) ∧
    (plate.eventually x ↔ Two.CM.Terminates p σ) ∧
    ((∀a,∃t,a≤t ∧ sparse (run x) t) ↔ Two.CM.Terminates p σ) := by
  let w := encode p σ
  let u := Nine.Repeat.unit (Triad.instanceFor p σ)
  have e := loaded w
  have o : (flow u (menu w) (board w)).Ordered :=
    fun k => ⟨_,(pipe h).fifo (Eye.begins _) (active e) k⟩
  have sound : plate.eventually (armed w) → Two.CM.Terminates p σ := by
    rintro ⟨t,b⟩
    rw [restart,←run_add] at b
    exact (Triad.universal p σ).mp ((alarm u _ e o).mp ⟨_,b⟩)
  have late : Two.CM.Terminates p σ → ∀a,∃t,a≤t ∧ sparse (run (armed w)) t := by
    intro z a
    obtain ⟨t,l,b⟩ := (repeated u _ e o).mpr ((Triad.universal p σ).mpr z) (length*n w+a)
    refine ⟨t-length*n w,by omega,(detector w _).mpr ?_⟩
    rw [restart,←run_add,Nat.add_sub_of_le (by omega)]
    exact ((loaded w).every t).1.mp b
  have once : (∀a,∃t,a≤t ∧ sparse (run (armed w)) t) → plate.eventually (armed w) := by
    intro z
    obtain ⟨t,_,b⟩ := z 0
    exact ⟨t,(detector w t).mp b⟩
  exact ⟨returns h,detector w,⟨sound,once ∘ late⟩,⟨sound ∘ once,late⟩⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Short
