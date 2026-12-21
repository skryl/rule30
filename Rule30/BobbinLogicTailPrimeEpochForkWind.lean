import Rule30.TransitWakeCounter

/-!
A western carrier with spatial period 36 and left-moving period
three. The permanent zero at address 0 protects a mark at address
one. Temporal phase zero is the physical initial carrier phase.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochFork
open Rule30.Carrier (ray Agree)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000


def phase : Fin 3 → Nat
  | 0 => 0xcae2d4f46
  | 1 => 0xf46cae2d4
  | _ => 0x2d4f46cae

def pos (t : Nat) : Fin 3 := ⟨t%3,by omega⟩
def wind (t : Nat) (j : Int) := (phase (pos t)).testBit (j%36).toNat
def stock : Row := wind 0

private theorem finite : ∀t : Fin 3,∀i : Fin 36,
    let bit := (phase t).testBit
    localRule (bit ((i.val+34)%36)) (bit ((i.val+35)%36)) (bit i.val)=
      (phase (pos (t.val+1))).testBit i.val := by
  decide +kernel

theorem run (t : Nat) : ray stock t=wind t := by
  induction t with
  | zero => exact Transit.Wake.start _
  | succ t ih =>
    funext j
    rw [Carrier.advance,ih,wind,wind,wind,wind]
    have q := finite (pos t) ⟨(j%36).toNat,by omega⟩
    dsimp only at q
    rw [show pos ((pos t).val+1)=pos (t+1) by apply Fin.ext;simp only [pos];omega] at q
    rw [show ((j-2)%36).toNat=((j%36).toNat+34)%36 by omega,
        show ((j-1)%36).toNat=((j%36).toNat+35)%36 by omega]
    exact q

theorem period (s n : Nat) : ray stock (s+3*n)=ray stock s := by
  rw [run,run]
  funext j
  rw [wind,wind,show pos (s+3*n)=pos s by apply Fin.ext;simp only [pos];omega]

theorem low (t : Nat) : ray stock t 0=false := by
  rw [run,wind]
  exact (show ∀i : Fin 3,(phase i).testBit (0:Nat)=false by decide +kernel) (pos t)

theorem same (t : Nat) (i j : Int) (h : i%36=j%36) :
    ray stock t i=ray stock t j := by rw [run,wind,wind,h]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochFork
