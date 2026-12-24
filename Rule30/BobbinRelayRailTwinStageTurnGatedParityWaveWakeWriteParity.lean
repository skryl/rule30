import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeWriteLinks

/-!
Elementary finite XOR identities used to turn the physical toggle law into dependence on each generated bit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Write
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- XOR of a finite set of samples, in increasing order. -/
def parity (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | n+1 => parity f n ^^ f n

theorem agrees {f g : Nat → Bool} {n : Nat} (h : ∀i<n,f i=g i) :
    parity f n=parity g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [parity,parity,h n (by omega),ih (fun i l => h i (by omega))]

theorem cross (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d))=((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem combine (f g : Nat → Bool) (n : Nat) :
    parity (fun i => f i ^^ g i) n=(parity f n ^^ parity g n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [parity,parity,parity,ih,cross]

theorem nil (n : Nat) : parity (fun _ => false) n=false := by
  induction n with
  | zero => rfl
  | succ n ih => rw [parity,ih];rfl

theorem swap (f : Nat → Nat → Bool) (n m : Nat) :
    parity (fun i => parity (f i) m) n=
      parity (fun j => parity (fun i => f i j) n) m := by
  induction n with
  | zero => exact (nil m).symm
  | succ n ih =>
    rw [parity,ih]
    exact (combine (fun j => parity (fun i => f i j) n) (f n) m).symm

theorem single {f : Nat → Bool} {i n : Nat} (a : i<n)
    (h : ∀j<n, j≠i → f j=false) : parity f n=f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases l : i=n
    · subst i
      have k : parity f n=parity (fun _ => false) n :=
        agrees (fun j e => h j (by omega) (by omega))
      rw [parity,k,nil,Bool.false_xor]
    rw [parity,h n (by omega) (by omega),Bool.xor_false]
    exact ih (by omega) (fun j e => h j (by omega))

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Write
