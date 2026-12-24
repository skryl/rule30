import Rule30.BobbinRelayRailTwinStageTurnGatedParityBankSample

/-!
One physical bit per rank determines each residue of the front length.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- Decode low to high. The phase calibration depends only on rank
and the lower digits already recovered. -/
def decode (d : Nat) (b : Tape) : Nat → Nat
  | 0 => 0
  | n+1 => let a := decode d b n
           if b n=signal d n a then a else a+2^n

theorem periodic (d m r : Nat) :
    signal d m (r+2^(m+1))=signal d m r := by
  rw [Nat.pow_succ,Nat.mul_two,←Nat.add_assoc,flip,flip,Bool.not_not]

theorem reduces (d m r : Nat) : signal d m (r%2^(m+1))=signal d m r := by
  have eq (s k : Nat) :
      signal d m (s+2^(m+1)*k)=signal d m s := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,←Nat.add_assoc,periodic,ih]
  have h := eq (r%2^(m+1)) (r/2^(m+1))
  rw [Nat.mod_add_div] at h
  exact h.symm

theorem casesMod (r b : Nat) (h : 0<b) :
    r%(b+b)=r%b ∨ r%(b+b)=r%b+b := by
  have z : r%(b+b)%b=r%b := Nat.mod_mod_of_dvd r (by exact Nat.dvd_add (Nat.dvd_refl _) (Nat.dvd_refl _))
  have u := Nat.mod_lt r (by omega : 0<b+b)
  by_cases l : r%(b+b)<b
  · exact Or.inl ((Nat.mod_eq_of_lt l).symm.trans z)
  have e := Nat.mod_eq_sub_mod (by omega : b≤r%(b+b))
  rw [Nat.mod_eq_of_lt (by omega : r%(b+b)-b<b)] at e
  exact Or.inr (by omega)

theorem decoded {d r n : Nat} {b : Tape} (h : ∀m<n,b m=signal d m r) :
    decode d b n=r%2^n := by
  induction n with
  | zero => simpa [decode] using (Nat.mod_one r).symm
  | succ n ih =>
    rw [decode,ih (fun m u => h _ (by omega)),h n (by omega),←reduces d n r]
    have g := casesMod r (2^n) (by exact Nat.pow_pos (by decide))
    rw [←Nat.mul_two,←Nat.pow_succ] at g
    rcases g with e|e
    · rw [e]
      simp
    rw [e,flip]
    simp

theorem residue {d r s n : Nat} :
    (∀m<n,signal d m r=signal d m s) ↔ r%2^n=s%2^n := by
  constructor
  · intro h
    let b : Tape := fun i => signal d i r
    exact (decoded (d:=d) (r:=r) (n:=n) (b:=b) (fun _ _ => rfl)).symm.trans (decoded h)
  intro e m l
  have v : 2^(m+1) ∣ (2^n : Nat) := Nat.pow_dvd_pow _ l
  have a := congrArg (fun z => z%2^(m+1)) e
  dsimp only at a
  rw [Nat.mod_mod_of_dvd _ v,Nat.mod_mod_of_dvd _ v] at a
  rw [←reduces d m r,←reduces d m s,a]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank
