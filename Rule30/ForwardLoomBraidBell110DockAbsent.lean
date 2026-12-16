import Rule30.ForwardLoomBraidBell110DockCrossing

namespace Rule30.ForwardLoom.Braid.Bell110Dock.Cert
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly
open Routing (Op)
open Routing.Op (LeftEq readied)
open Packet (Has agree evolve)
open Plan.Packed (join)

open Plan.Packed (ones)
open Home (beat label)

def mismatch : Nat → Nat
  | 0 => 0
  | j+1 => mismatch j |||
      ((samples>>>j) ^^^ (if (350:Nat).testBit j then ones 17533 else 0))

theorem mask : agree 17533 (mismatch 13) (ones 17533)=true := by decide +kernel

theorem clear (i : Nat) (l : i<17533) : ¬Matches samples.testBit i := by
  intro h
  have z (n : Nat) (u : n≤13) : (mismatch n).testBit i=false := by
    induction n with
    | zero => simp [mismatch]
    | succ n ih =>
      have a := h ⟨n,by omega⟩
      change samples.testBit (i+n)=(350:Nat).testBit n at a
      rw [mismatch,Nat.testBit_or,ih (by omega),Nat.testBit_xor,
        Nat.testBit_shiftRight,Nat.add_comm n,a]
      split <;> simp [*,l]
  have b := congrArg (fun v : Nat => v.testBit i) (beq_iff_eq.mp mask)
  simp [Nat.testBit_and,l,z 13 (by decide)] at b

def regular := beat (label 7)

theorem limits : ∀r : Fin 12,
    samples.testBit r.val=regular (52403+r.val) ∧
    samples.testBit (17533+r.val)=regular r.val := by decide +kernel

theorem extent {x : Row} (h : Raw x true) (i : Nat) (l : i<17545) :
    samples.testBit i=run x (53408+i) sensor := by
  by_cases b : i<12
  · rw [show 53408+i=1005+(52403+i) by omega,h.hears _ (by omega)]
    exact (limits ⟨i,b⟩).1
  by_cases c : i<17533
  · exact interior h i (by omega) c
  rw [show 53408+i=period+(1005+(i-17533)) by unfold period;omega,
    run_add,h.next.hears _ (by omega)]
  have q := (limits ⟨i-17533,by omega⟩).2
  dsimp only at q
  rwa [Nat.add_sub_of_le (by omega)] at q

theorem unbroken {x : Row} (h : Raw x true) (t : Nat) : run x t sensor=rhythm t := by
  apply Decidable.byContradiction
  intro g
  exact Bool.noConfusion ((h.difference t).mp g).2

theorem transit : ∀i : Fin 101,¬Matches regular i.val := by
  unfold Matches
  decide +kernel

theorem period101 (t j : Nat) : regular (t+j)=regular (t%101+j) := by
  rw [regular,beat,beat,if_neg,if_neg,Rotor.Front.Pair.Compass.stock,Rotor.Front.Pair.Compass.stock]
  · exact Rotor.Front.Pair.Compass.bit.same (by omega)
  · intro a
    exact (by decide : label 7≠0) a.1
  intro a
  exact (by decide : label 7≠0) a.1

theorem absent : Absent := by
  intro t p
  let x := board true (fun _ => false)
  have h : Raw x true := starts _ _
  by_cases b : 1005≤t.val ∧ t.val<53408
  · apply transit ⟨(t.val-1005)%101,by omega⟩
    intro j
    have v := h.hears (t.val-1005+j.val) (by omega)
    rw [show 1005+(t.val-1005+j.val)=t.val+j.val by omega,unbroken h] at v
    exact (period101 (t.val-1005) j.val).symm.trans (v.symm.trans (p j))
  let i := if t.val<1005 then t.val+16528 else t.val-53408
  have l : i<17533 := by unfold i;split <;> omega
  apply clear i l
  intro j
  have r : (53408+(i+j.val))%period=(t.val+j.val)%period := by
    unfold i period
    split <;> omega
  rw [extent h _ (by omega),unbroken h,rhythm,r]
  exact p j

end Rule30.ForwardLoom.Braid.Bell110Dock.Cert
