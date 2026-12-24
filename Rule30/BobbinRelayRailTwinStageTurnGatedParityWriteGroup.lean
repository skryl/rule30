import Rule30.BobbinRelayRailTwinStageTurnGatedParityWriteEnable

/-!
Each physical write is the selected binary digit, up to polarity determined only by lower digits.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Contrast
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def bit (m k : Nat) : Bool := decide (2^m≤k%2^(m+1))

theorem phase {m r k : Nat} {u v : Bool} (g : k%2^m=r)
    (e : u=v ↔ r=k%2^(m+1)) : v=(u ^^ bit m k) := by
  have w : 0<2^m := Nat.pow_pos (by decide)
  have h := casesMod k (2^m) w
  have t := Nat.mod_lt k w
  rw [←Nat.mul_two,←Nat.pow_succ,g] at h
  unfold bit
  rcases h with a|a
  · rw [a,show decide (2^m≤r)=false by exact decide_eq_false (by omega),Bool.xor_false];exact ((e.mpr a.symm).symm)
  have z : u≠v := fun b => (show r≠k%2^(m+1) by rw [a];omega) (e.mp b)
  rw [a,show decide (2^m≤r+2^m)=true by simp]
  cases u <;> cases v <;> first | rfl | contradiction

/-- At every width above m, the same first low and the same polarity work
for all legal counts whose m low digits are the specified residue r. -/
theorem group {m r : Nat} (l : 1≤m) (g : r<2^m) :
    ∃d≤length (tap m),∃b : Bool,
      ∀n i j c,m<n → i<2^n → j<2^n → Rear.cost j≤i → (i-Rear.cost j)%2^m=r →
        let x := initial (extent n) i j c
        let s := pulses (extent n) i j
        Starts x s c ∧ Enabled x (after s) d (tap m) ∧
          layer x (after s+d) (tap m)=(b ^^ bit m (i-Rear.cost j)) := by
  have a : r<2^(m+1) := by rw [Nat.pow_succ];omega
  have f : 0<2^(m+1) := Nat.pow_pos (by decide)
  let R := pulses (extent (m+1)) r 0
  let y := initial (extent (m+1)) r 0 false
  have e : Rear.cost 0≤r := Nat.zero_le _
  have u : R%2^m=r := (residueAt e (n:=m+1) (m:=m) (by omega)).trans (Nat.mod_eq_of_lt g)
  have v : R%2^(m+1)=r := (residueAt e (n:=m+1) (m:=m+1) (Nat.le_refl _)).trans
    (Nat.mod_eq_of_lt a)
  have h : Live y R := entered (legal a) (legal f) false (Nat.le_refl _)
  obtain ⟨d,t,w⟩ := shared h l
  refine ⟨d,t,layer y (after R+d) (tap m),?_⟩
  intro n i j c k p q z o
  have b := w _ _ (entered (legal p) (legal q) c (Nat.le_refl _))
    (u.trans ((residueAt z (Nat.le_of_lt k)).trans o).symm)
  have C := b.2
  rw [v,residueAt z k] at C
  exact ⟨starts (legal p) (legal q) c,b.1,phase o C⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Contrast
