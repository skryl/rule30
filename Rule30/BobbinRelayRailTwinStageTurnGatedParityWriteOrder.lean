import Rule30.BobbinRelayRailTwinStageTurnGatedParityWriteParity

/-!
The least differing digit of a legal modified count is also the least differing digit of its pulse count.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Contrast
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {m n r s N i j : Nat}

theorem least (e : r%2^n≠s%2^n) : ∃m<n,Digit m r s := by
  induction n with
  | zero =>
    rw [Nat.pow_zero,Nat.mod_one,Nat.mod_one] at e
    contradiction
  | succ n ih =>
    by_cases g : r%2^n=s%2^n
    · exact ⟨n,by omega,g,e⟩
    obtain ⟨m,l,w⟩ := ih g
    exact ⟨m,by omega,w⟩

theorem firstDigit (g : Digit m r s) (l : 1≤m) : odd r=odd s := by
  have v : (2:Nat) ∣ 2^m := Nat.pow_dvd_pow _ l
  have e := congrArg (fun n => n%2) g.1
  dsimp only at e
  rw [Nat.mod_mod_of_dvd _ v,Nat.mod_mod_of_dvd _ v] at e
  rw [odd,odd,e]

theorem residueAt {p : Nat} (e : Rear.cost j≤p)
    (l : m≤n) :
    pulses (extent n) p j%2^m=(p-Rear.cost j)%2^m := by
  have d : pulses (extent n) p j=bias (extent n)+62+(p-Rear.cost j) := by
    unfold pulses
    cases j <;> simp [credit,Rear.cost] at e ⊢ <;> omega
  have z : 2^m ∣ bias (extent n)+62 :=
    Nat.dvd_trans (Nat.pow_dvd_pow (2:Nat) l) (aligned n)
  rw [d,Nat.add_mod,Nat.mod_eq_zero_of_dvd z,Nat.zero_add,Nat.mod_mod]

theorem lifted {k v : Nat} (e : Rear.cost j≤i)
    (f : Rear.cost v≤k) (l : m<n)
    (g : Digit m (i-Rear.cost j) (k-Rear.cost v)) :
    Digit m (pulses (extent n) i j) (pulses (extent n) k v) := by
  unfold Digit
  rw [residueAt e (n:=n) (Nat.le_of_lt l),residueAt f (n:=n) (Nat.le_of_lt l),
    residueAt e (n:=n) (m:=m+1) l,residueAt f (n:=n) (m:=m+1) l]
  exact g

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Contrast
