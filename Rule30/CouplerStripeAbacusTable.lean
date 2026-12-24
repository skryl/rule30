import Rule30.CouplerStripeAbacusPacket

/-! Per residue, a finite collision table gives two individual
repair decisions followed by the first restoration of eight pairs.
The last three sites read out the residue at that restoration. -/
namespace Rule30.WriteChain.Abacus
open Strip Halo
open Rule30.Coupler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def pause (r : Fin 8) := if digit r.val then 8 else 4
def carry (r : Fin 8) := decide (r.val%4<2)
def again (c : Bool) := if c then 9 else 5
def finish (r : Fin 8) : Nat :=
  match r.val with
  | 0 => 36 | 1 => 53 | 2 => 40 | 3 => 38
  | 4 => 39 | 5 => 44 | 6 => 35 | _ => 45
def decode (u v w : Bool) : Fin 8 :=
  match u,v,w with
  | true,true,true => 0
  | true,false,true => 1
  | false,false,false => 2
  | false,true,false => 3
  | true,true,false => 4
  | false,false,true => 5
  | false,true,true => 6
  | true,false,false => 7

def stripe17 (z : Nat) := z%2^17=87381
def quiet (z : Nat) : Nat → Bool
  | 0 => true
  | n+1 => (z%2^17 != 87381) && quiet (update z) n

theorem intervals : ∀r : Fin 8, pause r+again (carry r)<finish r ∧ finish r≤53 :=
  by decide +kernel
theorem distinct : ∀r s : Fin 8,finish r=finish s → r=s := by decide +kernel

theorem latch : ∀r : Fin 8,
    (view r (pause r)).testBit 7=carry r ∧
    (view r (pause r)).testBit 3=true ∧ (view r (pause r)).testBit 4=true ∧
    (view r (pause r)).testBit 5=false ∧ (view r (pause r)).testBit 6=false :=
  by decide +kernel

theorem clocked : ∀r : Fin 8,
    quiet (packet r) (finish r)=true ∧ view r (finish r)%2^17=87381 :=
  by decide +kernel

theorem tags : ∀r : Fin 8,
    let z := view r (finish r)
    decode (z.testBit 18) (z.testBit 29) (z.testBit 34)=r :=
  by decide +kernel

private theorem slide (z t : Nat) : roll z (t+1)=roll (update z) t := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg update ih

theorem quiet.before {z n : Nat} (h : quiet z n=true) (t : Nat) (u : t<n) :
    ¬stripe17 (roll z t) := by
  induction n generalizing z t with
  | zero => omega
  | succ n ih =>
    rw [quiet,Bool.and_eq_true] at h
    cases t with
    | zero =>
      change z%2^17≠87381
      simpa using h.1
    | succ t =>
      rw [slide]
      exact ih h.2 t (by omega)

end Rule30.WriteChain.Abacus
