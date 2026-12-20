import Rule30.LampStopMeterLiveParity

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
set_option Elab.async false
set_option maxHeartbeats 16000000

/-!
The tested conjunction is a live event. A counterfactual must
change precisely one actual cell. Altering it shifts the final
report by one complete 30-tick period exactly when the parity gate
is open, preserving the final register and all later operands.
-/

namespace Field.Machine.Finite.Beacon.Parity
open Dispatch (Selected)
variable {p q : Bits} {k d : Nat}

def shifted (a b : Bits) (k d : Nat) :=
  let c := bit a k (d+1)
  count a b (k+d)-(c && b k).toNat+(c && !b k).toNat

def observed (p q a b : Bits) (k d : Nat) :=
  Dispatch.diagnostic (load p q a b) (age a b k d) (site a b k d) (!(bit a k (d+1) && b k))

theorem changed (a b : Bits) (h : Selected p q (k+d)) :
    Dispatch.Report (observed p q a b k d) ⟨result a (k+d),shifted a b k d⟩ := by
  have t := readout a b h
  obtain ⟨r,g⟩ := (unique (first a b h) _ _).mp t.result
  have s := t.effect
  rw [Charge.observed,t.generated,Charge.pin,
      show Charge.moment (prior a b k d)=age a b k d by unfold prior age Charge.moment Charge.base;omega,
      g] at s
  let w := (Dispatch.follow (script a b) k (bit a k (d+1))).pulses
  have v : prior a b k d+Charge.toll (!(b k)) (bit a k (d+1))+w=shifted a b k d := by
    rw [g] at r
    unfold w shifted Charge.toll
    unfold due Charge.toll at r
    dsimp only
    omega
  rw [←v]
  exact s

theorem sensitive (a b : Bits) (k d : Nat) :
    (shifted a b k d≠count a b (k+d) ↔ bit a k (d+1)=true) ∧
    (shifted a b k d<count a b (k+d) ↔ (bit a k (d+1) && b k)=true) := by
  unfold shifted count
  cases bit a k (d+1) <;> cases b k <;> simp <;> omega

theorem date (a b : Bits) (h : Selected p q (k+d)) :
    let s := due 5 (count a b (k+d)) (result a (k+d))
    let v := due 5 (shifted a b k d) (result a (k+d))
    let c := bit a k (d+1)
    First (load p q a b) (s-7) (result a (k+d)) ∧
    Dispatch.Window (observed p q a b k d) (v-7) (result a (k+d)) ∧
    s+30*(c && !b k).toNat=v+30*(c && b k).toNat := by
  refine ⟨first a b h,(changed a b h).1,?_⟩
  dsimp only [due,shifted,count]
  cases bit a k (d+1) <;> cases b k <;> simp <;> omega

end Field.Machine.Finite.Beacon.Parity
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
